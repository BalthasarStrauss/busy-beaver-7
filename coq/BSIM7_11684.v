(* BSIM7_11684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3796098193247 ops=20868268 p=12 *)
Lemma bsim_11684_00 : halts (TM_from_str "1RB0RC_0RC0RB_1RD0RE_1LE0LF_1LA0LD_1LD0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20868284). vm_cast_no_check (eq_refl (Some true)). Qed.
