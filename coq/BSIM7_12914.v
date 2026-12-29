(* BSIM7_12914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181708204671 ops=40018150 p=12 *)
Lemma bsim_12914_00 : halts (TM_from_str "1RB1RD_0LC1RA_---1LA_0LF0RE_1LB1RE_0LC0LG_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40018166). vm_cast_no_check (eq_refl (Some true)). Qed.
