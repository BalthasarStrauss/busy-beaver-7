(* BSIM7_2221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20332193735 ops=11392961 p=12 *)
Lemma bsim_2221_00 : halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1RA_1LB0LE_1LG0RB_1LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11392977). vm_cast_no_check (eq_refl (Some true)). Qed.
