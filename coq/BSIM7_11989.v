(* BSIM7_11989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32490810507504 ops=26761696 p=12 *)
Lemma bsim_11989_00 : halts (TM_from_str "1RB0LG_1RC0LE_0LD0RF_1LB1LE_1LA1LD_1RC0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26761712). vm_cast_no_check (eq_refl (Some true)). Qed.
