(* BSIM7_18726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23442231870810 ops=24476527 p=12 *)
Lemma bsim_18726_00 : halts (TM_from_str "1RB1RD_1LB1RC_0RG1LA_---0RE_0RB1RF_1RA1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
