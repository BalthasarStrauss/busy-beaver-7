(* BSIM7_7084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7313854953654 ops=20516108 p=10 *)
Lemma bsim_7084_00 : halts (TM_from_str "1RB0RG_0RC0LD_1RD1RF_1LE1RA_1LB0LE_1RC0RC_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20516124). vm_cast_no_check (eq_refl (Some true)). Qed.
