(* BSIM7_1187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019798411 ops=88783930 p=9 *)
Lemma bsim_1187_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA1LD_0RG0RF_1LA1RF_1LG---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
