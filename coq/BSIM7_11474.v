(* BSIM7_11474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50673352903 ops=47474621 p=6 *)
Lemma bsim_11474_00 : halts (TM_from_str "1RB0RA_1RC1RG_0LD0RA_---1RE_1LD1LF_1LG1LB_1RB0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47474637). vm_cast_no_check (eq_refl (Some true)). Qed.
