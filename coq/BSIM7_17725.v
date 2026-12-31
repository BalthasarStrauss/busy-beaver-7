(* BSIM7_17725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67230891380705 ops=22582259 p=12 *)
Lemma bsim_17725_00 : halts (TM_from_str "1RB0RA_1LC0LB_1RD0LB_0RG1RE_1RF---_1LA0RC_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22582275). vm_cast_no_check (eq_refl (Some true)). Qed.
