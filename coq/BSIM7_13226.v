(* BSIM7_13226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55422592860657 ops=35252297 p=10 *)
Lemma bsim_13226_00 : halts (TM_from_str "1RB0LF_0RC1RG_1RD0LA_1RE0RD_1LF1RB_1LA0LF_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35252313). vm_cast_no_check (eq_refl (Some true)). Qed.
