(* BSIM7_2009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68876427982444 ops=28924600 p=12 *)
Lemma bsim_2009_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RF_1LE0LA_1LA1LG_0LA0RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28924616). vm_cast_no_check (eq_refl (Some true)). Qed.
