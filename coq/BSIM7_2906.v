(* BSIM7_2906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70449823732569 ops=36546766 p=12 *)
Lemma bsim_2906_00 : halts (TM_from_str "1RB0RD_0RC0LE_0LC1LD_1RA0LB_1LG1RF_0RA1RF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36546782). vm_cast_no_check (eq_refl (Some true)). Qed.
