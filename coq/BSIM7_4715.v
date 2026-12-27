(* BSIM7_4715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112135846521 ops=32458042 p=12 *)
Lemma bsim_4715_00 : halts (TM_from_str "1RB1RB_1LC0RC_0LA0LD_1RE1LD_1LA1RF_1RG0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458058). vm_cast_no_check (eq_refl (Some true)). Qed.
