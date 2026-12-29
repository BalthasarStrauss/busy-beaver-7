(* BSIM7_13702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43389150716 ops=21080065 p=12 *)
Lemma bsim_13702_00 : halts (TM_from_str "1RB0LD_1RC0LA_1LB0RG_1RD1RE_1LA0RF_1LB1RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21080081). vm_cast_no_check (eq_refl (Some true)). Qed.
