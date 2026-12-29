(* BSIM7_4165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76726987493435 ops=47088587 p=12 *)
Lemma bsim_4165_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_0LE---_1LC1LF_0LA1LF_1LF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47088603). vm_cast_no_check (eq_refl (Some true)). Qed.
