(* BSIM7_18832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48884099727 ops=25112513 p=12 *)
Lemma bsim_18832_00 : halts (TM_from_str "1RB0RE_0RC0LG_1LD0LE_0LE---_1RA1RF_1LC1RC_1RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.
