(* BSIM7_7378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18025812158 ops=20255804 p=8 *)
Lemma bsim_7378_00 : halts (TM_from_str "1RB0LC_1LA0RF_1RD1LA_0RE---_0RG1LA_1LB0RA_0LB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20255820). vm_cast_no_check (eq_refl (Some true)). Qed.
