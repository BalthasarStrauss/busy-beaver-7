(* BSIM7_2108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86638123298917 ops=29935170 p=12 *)
Lemma bsim_2108_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD0RB_1LA1RA_0LF0LC_0RA0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29935186). vm_cast_no_check (eq_refl (Some true)). Qed.
