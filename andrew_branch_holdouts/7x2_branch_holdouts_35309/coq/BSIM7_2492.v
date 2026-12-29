(* BSIM7_2492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906574799528 ops=17141431 p=12 *)
Lemma bsim_2492_00 : halts (TM_from_str "1RB1RF_1RC0RF_0RD0RB_1RE0LB_0LA1RC_1LG---_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141447). vm_cast_no_check (eq_refl (Some true)). Qed.
