(* BSIM7_10780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87592779654052 ops=45246660 p=12 *)
Lemma bsim_10780_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LC1RB_1RA1RE_1LA---_0LD1LG_1RG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45246676). vm_cast_no_check (eq_refl (Some true)). Qed.
