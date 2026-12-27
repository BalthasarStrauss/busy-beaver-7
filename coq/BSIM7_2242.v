(* BSIM7_2242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37155226146805 ops=31437540 p=10 *)
Lemma bsim_2242_00 : halts (TM_from_str "1RB1RG_0LC1RF_0LE1LD_1LC0LA_1LA1LB_1RC---_0RA0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31437556). vm_cast_no_check (eq_refl (Some true)). Qed.
