(* BSIM7_11428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190037272467 ops=47330370 p=12 *)
Lemma bsim_11428_00 : halts (TM_from_str "1RB1LF_1LC1RB_1LA1LD_0RE1RF_1LB0LD_0LG0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47330386). vm_cast_no_check (eq_refl (Some true)). Qed.
