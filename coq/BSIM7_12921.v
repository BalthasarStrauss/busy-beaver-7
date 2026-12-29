(* BSIM7_12921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=295127886441749 ops=40574468 p=12 *)
Lemma bsim_12921_00 : halts (TM_from_str "1RB1RC_1RC0LA_1LD0RE_1RE0LD_1RF0RG_0RB0LB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40574484). vm_cast_no_check (eq_refl (Some true)). Qed.
