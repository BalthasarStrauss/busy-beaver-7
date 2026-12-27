(* BSIM7_9706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119837111245 ops=37661256 p=6 *)
Lemma bsim_9706_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LE1RF_1LB---_0RD0RG_1RA1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37661272). vm_cast_no_check (eq_refl (Some true)). Qed.
