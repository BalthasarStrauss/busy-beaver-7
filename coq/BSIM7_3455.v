(* BSIM7_3455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63737717679 ops=39389073 p=12 *)
Lemma bsim_3455_00 : halts (TM_from_str "1RB0LF_1RC0RG_1LD1LE_---1LC_0LA0RF_1LA1RG_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39389089). vm_cast_no_check (eq_refl (Some true)). Qed.
