(* BSIM7_4202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25862730737523 ops=26137702 p=12 *)
Lemma bsim_4202_00 : halts (TM_from_str "1RB---_1RC0RC_1LD1RF_1LG1LE_1RC0LB_1RA1RB_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26137718). vm_cast_no_check (eq_refl (Some true)). Qed.
