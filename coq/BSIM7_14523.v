(* BSIM7_14523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25574602811699 ops=24079265 p=8 *)
Lemma bsim_14523_00 : halts (TM_from_str "1RB1LD_1LC1RC_0RA0LD_1RE1LA_1RC0RF_0RG1RD_---0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24079281). vm_cast_no_check (eq_refl (Some true)). Qed.
