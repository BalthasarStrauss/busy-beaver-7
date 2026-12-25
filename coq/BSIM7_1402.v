(* BSIM7_1402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35845947778 ops=20748830 p=9 *)
Lemma bsim_1402_00 : halts (TM_from_str "1RB0LB_1LB1LC_1RD1RE_0RG0RB_0RA0LF_0LC1LF_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20748846). vm_cast_no_check (eq_refl (Some true)). Qed.
