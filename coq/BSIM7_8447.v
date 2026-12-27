(* BSIM7_8447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=161628392805665 ops=39846229 p=12 *)
Lemma bsim_8447_00 : halts (TM_from_str "1RB1LF_1LC1RE_1RC0LD_1LA0RE_1RD0RC_0RC0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39846245). vm_cast_no_check (eq_refl (Some true)). Qed.
