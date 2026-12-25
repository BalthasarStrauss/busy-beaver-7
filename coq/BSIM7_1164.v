(* BSIM7_1164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857668931375 ops=21054524 p=12 *)
Lemma bsim_1164_00 : halts (TM_from_str "1RB0LC_0LC0RF_1LE1LD_1LC---_1LA1LA_1RG0RA_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21054540). vm_cast_no_check (eq_refl (Some true)). Qed.
