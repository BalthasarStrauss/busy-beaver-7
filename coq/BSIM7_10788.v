(* BSIM7_10788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66306894897365 ops=45277629 p=12 *)
Lemma bsim_10788_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RF1LD_1LE1LB_1RA1RF_1RB1RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45277645). vm_cast_no_check (eq_refl (Some true)). Qed.
