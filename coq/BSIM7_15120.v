(* BSIM7_15120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184430810943 ops=21648086 p=10 *)
Lemma bsim_15120_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_1LF1LA_0RG1RF_---0LC_1RC1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21648102). vm_cast_no_check (eq_refl (Some true)). Qed.
