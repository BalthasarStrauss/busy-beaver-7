(* BSIM7_3243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586176323429 ops=28661172 p=12 *)
Lemma bsim_3243_00 : halts (TM_from_str "1RB1LA_1LA0LC_0LF1LD_1RE1LB_0RC0RE_1RB1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
