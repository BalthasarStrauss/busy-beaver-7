(* BSIM7_17707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3212797817512 ops=21050311 p=12 *)
Lemma bsim_17707_00 : halts (TM_from_str "1RB0LC_0RC0RB_0LD1RF_1LE1LF_1RC0LD_0LG---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21050327). vm_cast_no_check (eq_refl (Some true)). Qed.
