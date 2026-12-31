(* BSIM7_17568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648598700311 ops=24775093 p=12 *)
Lemma bsim_17568_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_1LE---_1LF0LG_1RB0RF_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775109). vm_cast_no_check (eq_refl (Some true)). Qed.
