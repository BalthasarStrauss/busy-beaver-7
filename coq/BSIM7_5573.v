(* BSIM7_5573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72305452471 ops=26184134 p=12 *)
Lemma bsim_5573_00 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0RG_1LE0RE_---0LF_1LG1LC_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26184150). vm_cast_no_check (eq_refl (Some true)). Qed.
