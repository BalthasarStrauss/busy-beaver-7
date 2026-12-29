(* BSIM7_1219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019798409 ops=88783930 p=9 *)
Lemma bsim_1219_00 : halts (TM_from_str "1RB1LC_1LC0RE_1LD1LC_1RB0LA_1LG0RF_1LD1RF_1RG---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
