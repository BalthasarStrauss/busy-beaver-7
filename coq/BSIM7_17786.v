(* BSIM7_17786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11614133910192 ops=20185852 p=12 *)
Lemma bsim_17786_00 : halts (TM_from_str "1RB1RD_1RC1RG_1LD1RG_1RA0LE_0LD0LF_1LA1LE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20185868). vm_cast_no_check (eq_refl (Some true)). Qed.
