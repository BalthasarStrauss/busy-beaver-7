(* BSIM7_11960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=756633044024 ops=24096451 p=12 *)
Lemma bsim_11960_00 : halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA1LF_0LA0RB_0LG---_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24096467). vm_cast_no_check (eq_refl (Some true)). Qed.
