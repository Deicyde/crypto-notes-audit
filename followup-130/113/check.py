"""Verify the public single-block example using the local OpenSSL executable."""
import subprocess

key = "000102030405060708090a0b0c0d0e0f"
plaintext = bytes.fromhex("00112233445566778899aabbccddeeff")
expected = bytes.fromhex("69c4e0d86a7b0430d8cdb78070b4c55a")
actual = subprocess.check_output(
    ["openssl", "enc", "-aes-128-ecb", "-nosalt", "-nopad", "-K", key],
    input=plaintext)
assert actual == expected
for block in [plaintext, bytes.fromhex(key), expected]:
    n = int.from_bytes(block, 'big')
    assert bytes((n >> (8*(15-(4*c+i)))) & 255
                 for c in range(4) for i in range(4)) == block
print(f"One AES-128 block matched the public example, ciphertext = {actual.hex()}")
