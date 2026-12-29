(* BSIM7_13387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50866845620 ops=30756089 p=10 *)
Lemma bsim_13387_00 : halts (TM_from_str "1RB---_1LC1RC_0RE0LD_1LB1LG_0RB1RF_1RG0RA_0LD0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30756105). vm_cast_no_check (eq_refl (Some true)). Qed.
