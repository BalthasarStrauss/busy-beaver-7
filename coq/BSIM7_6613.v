(* BSIM7_6613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145194939732 ops=35973625 p=12 *)
Lemma bsim_6613_00 : halts (TM_from_str "1RB0RG_1LC0RF_0RD1LB_---0RE_1RF1RB_1RA1LG_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35973641). vm_cast_no_check (eq_refl (Some true)). Qed.
