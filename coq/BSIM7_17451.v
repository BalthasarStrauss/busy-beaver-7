(* BSIM7_17451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31355287862259 ops=24491150 p=12 *)
Lemma bsim_17451_00 : halts (TM_from_str "1RB1RF_1RC0LD_1LD---_1LE1LD_0RF0LD_1RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24491166). vm_cast_no_check (eq_refl (Some true)). Qed.
