(* BSIM7_18305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42084698496953 ops=22557869 p=12 *)
Lemma bsim_18305_00 : halts (TM_from_str "1RB1RD_0RC---_1LD1RC_0RE0RA_1LF1RC_1LG0LF_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22557885). vm_cast_no_check (eq_refl (Some true)). Qed.
