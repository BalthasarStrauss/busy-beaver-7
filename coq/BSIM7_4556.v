(* BSIM7_4556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48471460652555 ops=25206448 p=10 *)
Lemma bsim_4556_00 : halts (TM_from_str "1RB0LA_1LB1LC_1RD1LA_0RE1RD_1RA0RF_---1RG_0RF0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25206464). vm_cast_no_check (eq_refl (Some true)). Qed.
