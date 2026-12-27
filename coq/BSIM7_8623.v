(* BSIM7_8623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29386481658321 ops=33681215 p=12 *)
Lemma bsim_8623_00 : halts (TM_from_str "1RB1LB_1RC0LA_1LD1RF_0RA0RE_1RG1LB_1LE1RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.
