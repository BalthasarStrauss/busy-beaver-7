(* BSIM7_2990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79165022800419 ops=28453749 p=10 *)
Lemma bsim_2990_00 : halts (TM_from_str "1RB1RA_0RC0RA_0LD0RD_1LE1RG_1LF1LE_0RD0LB_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28453765). vm_cast_no_check (eq_refl (Some true)). Qed.
