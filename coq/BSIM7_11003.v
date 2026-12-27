(* BSIM7_11003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965067925583 ops=46514925 p=8 *)
Lemma bsim_11003_00 : halts (TM_from_str "1RB0RC_1LA1LE_---1LD_1RE0LF_0RF0RD_1LG0RA_1LD0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.
