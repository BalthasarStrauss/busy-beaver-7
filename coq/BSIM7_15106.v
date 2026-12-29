(* BSIM7_15106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26504748584163 ops=20613883 p=12 *)
Lemma bsim_15106_00 : halts (TM_from_str "1RB1RE_1LC1RE_1LG1LD_1RA0LD_1RF0RF_1RD0RB_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20613899). vm_cast_no_check (eq_refl (Some true)). Qed.
