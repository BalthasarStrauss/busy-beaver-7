(* BSIM7_3438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149507882773048 ops=39152033 p=12 *)
Lemma bsim_3438_00 : halts (TM_from_str "1RB0LG_1LC1RF_0LE0LD_0LB1RD_1LF---_1LA0RF_1LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39152049). vm_cast_no_check (eq_refl (Some true)). Qed.
