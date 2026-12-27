(* BSIM7_5514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51616216226048 ops=35340566 p=12 *)
Lemma bsim_5514_00 : halts (TM_from_str "1RB1RG_1RC0LE_1RD1RF_0RE0LD_1LF0RC_1LB0RA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35340582). vm_cast_no_check (eq_refl (Some true)). Qed.
