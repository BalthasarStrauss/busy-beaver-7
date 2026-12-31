(* BSIM7_17371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907566041529 ops=24334450 p=4 *)
Lemma bsim_17371_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RF_1LE0RG_1RB0LF_1RE1LA_0LC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24334466). vm_cast_no_check (eq_refl (Some true)). Qed.
