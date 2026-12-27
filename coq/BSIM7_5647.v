(* BSIM7_5647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21846322679 ops=35495452 p=12 *)
Lemma bsim_5647_00 : halts (TM_from_str "1RB0LF_1RC0LE_0LD0RD_1RE1LC_1RF1RA_1RG1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35495468). vm_cast_no_check (eq_refl (Some true)). Qed.
