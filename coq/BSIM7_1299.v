(* BSIM7_1299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49088942730 ops=21360709 p=12 *)
Lemma bsim_1299_00 : halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RF_---0RF_1RA0LG_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21360725). vm_cast_no_check (eq_refl (Some true)). Qed.
