(* BSIM7_7874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256140846329 ops=32943041 p=4 *)
Lemma bsim_7874_00 : halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_1LE0RB_1RA0LC_1RC---_1RB1RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32943057). vm_cast_no_check (eq_refl (Some true)). Qed.
