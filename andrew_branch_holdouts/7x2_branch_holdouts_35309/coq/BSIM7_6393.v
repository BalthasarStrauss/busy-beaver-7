(* BSIM7_6393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49704913911 ops=118623705 p=4 *)
Lemma bsim_6393_00 : halts (TM_from_str "1RB1LG_0RC0RB_1RD0RA_0LE---_1LG0RF_1LD1LF_0LA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 118623721). vm_cast_no_check (eq_refl (Some true)). Qed.
