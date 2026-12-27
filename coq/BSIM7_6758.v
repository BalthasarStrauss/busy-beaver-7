(* BSIM7_6758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42893959547010 ops=33878332 p=12 *)
Lemma bsim_6758_00 : halts (TM_from_str "1RB0LG_1LC1RF_0LE1LD_1LC0RB_1LA0LA_0RB0RF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33878348). vm_cast_no_check (eq_refl (Some true)). Qed.
