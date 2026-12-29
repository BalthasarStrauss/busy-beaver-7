(* BSIM7_13596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13843299095531 ops=21478371 p=9 *)
Lemma bsim_13596_00 : halts (TM_from_str "1RB0RC_1LA1RG_1LD1RD_1RE0LE_1LF1RA_1LD0LF_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21478387). vm_cast_no_check (eq_refl (Some true)). Qed.
