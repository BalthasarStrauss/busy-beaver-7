(* BSIM7_15139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30254084287367 ops=23672328 p=12 *)
Lemma bsim_15139_00 : halts (TM_from_str "1RB0RE_1LB0RC_1RA1RD_1LE1RF_0LC0LE_1RG---_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23672344). vm_cast_no_check (eq_refl (Some true)). Qed.
