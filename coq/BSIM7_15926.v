(* BSIM7_15926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51588112224996 ops=27729045 p=12 *)
Lemma bsim_15926_00 : halts (TM_from_str "1RB0RG_0RC0LA_1LD1LA_1LE0LA_1RG1LF_0LC---_0RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27729061). vm_cast_no_check (eq_refl (Some true)). Qed.
