(* BSIM7_5186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233364141375794 ops=32806538 p=9 *)
Lemma bsim_5186_00 : halts (TM_from_str "1RB0RA_0RC1RF_1RD0LA_1LE1RA_1RA0LF_0LG0LA_---0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 32806554). vm_cast_no_check (eq_refl (Some true)). Qed.
