(* BSIM7_16564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46496162554022 ops=21321321 p=12 *)
Lemma bsim_16564_00 : halts (TM_from_str "1RB0RB_1LC0RF_1LG1LD_0LE1RE_1RA0LC_1RA1LA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21321337). vm_cast_no_check (eq_refl (Some true)). Qed.
