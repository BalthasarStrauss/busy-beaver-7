(* BSIM7_5062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638189519230 ops=70668038 p=12 *)
Lemma bsim_5062_00 : halts (TM_from_str "1RB0LA_1RC---_0LD0LE_1RE1LA_1LA0LF_1RD1RG_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668054). vm_cast_no_check (eq_refl (Some true)). Qed.
