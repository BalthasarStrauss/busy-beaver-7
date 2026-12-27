(* BSIM7_3356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208630107790890 ops=38469610 p=12 *)
Lemma bsim_3356_00 : halts (TM_from_str "1RB1RD_1LC1RF_1RD0LC_0RE---_0LB1RA_1RG1RA_1LG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38469626). vm_cast_no_check (eq_refl (Some true)). Qed.
