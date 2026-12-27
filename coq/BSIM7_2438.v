(* BSIM7_2438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29386481658237 ops=33681215 p=12 *)
Lemma bsim_2438_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RD_1LA1RE_0RA0RF_1RG1LB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.
