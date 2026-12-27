(* BSIM7_10226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135551710736374 ops=43823083 p=12 *)
Lemma bsim_10226_00 : halts (TM_from_str "1RB0LA_0LC1RD_0LC1LA_0RE---_0RF0RA_0RG0LD_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43823099). vm_cast_no_check (eq_refl (Some true)). Qed.
