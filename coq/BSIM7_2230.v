(* BSIM7_2230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122472482167 ops=31407356 p=8 *)
Lemma bsim_2230_00 : halts (TM_from_str "1RB0LG_1LB1RC_1LA0RD_1LE0RF_0LF---_1LA1LF_0LD1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31407372). vm_cast_no_check (eq_refl (Some true)). Qed.
