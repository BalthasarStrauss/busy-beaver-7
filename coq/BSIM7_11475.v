(* BSIM7_11475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50672998399 ops=47474621 p=6 *)
Lemma bsim_11475_00 : halts (TM_from_str "1RB0RE_1RC1RE_1LD0RA_1LE1LB_1RB0LF_0LG1LD_---1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47474637). vm_cast_no_check (eq_refl (Some true)). Qed.
