(* BSIM7_16856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110572768247563 ops=23196703 p=12 *)
Lemma bsim_16856_00 : halts (TM_from_str "1RB0RA_1LC1LE_0LD1LC_0LE1LB_0RF1RA_1LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23196719). vm_cast_no_check (eq_refl (Some true)). Qed.
