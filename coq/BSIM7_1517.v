(* BSIM7_1517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16554613954354 ops=24512745 p=12 *)
Lemma bsim_1517_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0LF_0RA1RF_0RG---_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24512761). vm_cast_no_check (eq_refl (Some true)). Qed.
