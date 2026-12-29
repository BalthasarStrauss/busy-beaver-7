(* BSIM7_13230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039884012032 ops=35728416 p=12 *)
Lemma bsim_13230_00 : halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1LD_1RA0RC_0RA0RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728432). vm_cast_no_check (eq_refl (Some true)). Qed.
