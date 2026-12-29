(* BSIM7_1451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220598012640 ops=2524259 p=12 *)
Lemma bsim_1451_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA1LE_1LE1LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2524275). vm_cast_no_check (eq_refl (Some true)). Qed.
