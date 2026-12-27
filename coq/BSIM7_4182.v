(* BSIM7_4182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27752483516514 ops=23526555 p=12 *)
Lemma bsim_4182_00 : halts (TM_from_str "1RB0LB_1LC0LB_0RF1RD_---1RE_0RC0RE_1LF1LG_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23526571). vm_cast_no_check (eq_refl (Some true)). Qed.
