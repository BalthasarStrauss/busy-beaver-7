(* BSIM7_1780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2138914187850 ops=5621707 p=12 *)
Lemma bsim_1780_00 : halts (TM_from_str "1RB0LG_1LC0LD_1RB1LC_0LA1LE_1RF1LB_0RD0RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5621723). vm_cast_no_check (eq_refl (Some true)). Qed.
