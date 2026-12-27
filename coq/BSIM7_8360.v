(* BSIM7_8360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35074239100 ops=39255051 p=8 *)
Lemma bsim_8360_00 : halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_0RA0LB_1RC0RG_0LA0LC_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39255067). vm_cast_no_check (eq_refl (Some true)). Qed.
