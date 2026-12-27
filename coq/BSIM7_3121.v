(* BSIM7_3121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157356887987247 ops=37577422 p=12 *)
Lemma bsim_3121_00 : halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0LG0RE_1LF1RE_0LD1LB_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37577438). vm_cast_no_check (eq_refl (Some true)). Qed.
