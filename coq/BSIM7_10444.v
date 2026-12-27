(* BSIM7_10444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79037446322862 ops=44542335 p=10 *)
Lemma bsim_10444_00 : halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_1LC0LD_---1LF_0RA0RG_0RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44542351). vm_cast_no_check (eq_refl (Some true)). Qed.
