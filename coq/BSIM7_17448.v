(* BSIM7_17448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32038024548440 ops=24478340 p=12 *)
Lemma bsim_17448_00 : halts (TM_from_str "1RB0RC_1LC1LG_1RE1RD_0RF0RB_---1RF_1LA1RA_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24478356). vm_cast_no_check (eq_refl (Some true)). Qed.
