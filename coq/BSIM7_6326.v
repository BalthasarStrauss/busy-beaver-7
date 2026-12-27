(* BSIM7_6326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63149281926 ops=31001904 p=12 *)
Lemma bsim_6326_00 : halts (TM_from_str "1RB1LB_0LC1RE_0RE1LD_1LA0LF_1RB1RC_1LG1LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31001920). vm_cast_no_check (eq_refl (Some true)). Qed.
