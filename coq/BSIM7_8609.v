(* BSIM7_8609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311914239313 ops=32240983 p=12 *)
Lemma bsim_8609_00 : halts (TM_from_str "1RB---_1LC1RF_0LD1LC_1LE1LG_0RB0LF_1RB0RF_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32240999). vm_cast_no_check (eq_refl (Some true)). Qed.
