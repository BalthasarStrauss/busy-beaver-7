(* BSIM7_17831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18116208279901 ops=24646538 p=12 *)
Lemma bsim_17831_00 : halts (TM_from_str "1RB1RD_1LC0RD_1LF0LD_1LE0RA_1LC1RC_1LA1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24646554). vm_cast_no_check (eq_refl (Some true)). Qed.
