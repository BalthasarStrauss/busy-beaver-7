(* BSIM7_6340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87764291862941 ops=32960526 p=12 *)
Lemma bsim_6340_00 : halts (TM_from_str "1RB1LF_1RC0RB_1RD0RB_1LE0RG_1LA0LF_0LD1LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32960542). vm_cast_no_check (eq_refl (Some true)). Qed.
