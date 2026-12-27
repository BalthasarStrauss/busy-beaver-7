(* BSIM7_6375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63184924315818 ops=20383127 p=7 *)
Lemma bsim_6375_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0LA0LE_1LA0RF_0RG0RA_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.
