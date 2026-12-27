(* BSIM7_5504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66507138725269 ops=35252297 p=10 *)
Lemma bsim_5504_00 : halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1RE0RD_1LA1RB_1LA1RG_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35252313). vm_cast_no_check (eq_refl (Some true)). Qed.
