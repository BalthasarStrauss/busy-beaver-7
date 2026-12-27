(* BSIM7_3776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30208128305590 ops=20599666 p=12 *)
Lemma bsim_3776_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LD1RB_---0LE_1LB1LF_1LG1RF_0LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20599682). vm_cast_no_check (eq_refl (Some true)). Qed.
