(* BSIM7_9819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51852357738086 ops=43051166 p=8 *)
Lemma bsim_9819_00 : halts (TM_from_str "1RB0RF_0RC0LF_1LD1RF_1LE1LD_1LA0LD_0RG1RA_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43051182). vm_cast_no_check (eq_refl (Some true)). Qed.
