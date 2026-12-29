(* BSIM7_1213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019798411 ops=88783930 p=9 *)
Lemma bsim_1213_00 : halts (TM_from_str "1RB1LC_1LC0RE_1LD1LC_1RB0LA_0RG0RF_1LD1RF_0LG---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
