(* BSIM7_8506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66468433102157 ops=40181458 p=7 *)
Lemma bsim_8506_00 : halts (TM_from_str "1RB1RA_0RC0RF_1LD1RF_1LE0LD_0RA1LD_0LG1RE_1LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40181474). vm_cast_no_check (eq_refl (Some true)). Qed.
