(* BSIM7_14750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275843064408 ops=20306528 p=12 *)
Lemma bsim_14750_00 : halts (TM_from_str "1RB1LE_0LC1LD_0RD1LC_1RG0LE_1LF---_1LB0RA_1LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
