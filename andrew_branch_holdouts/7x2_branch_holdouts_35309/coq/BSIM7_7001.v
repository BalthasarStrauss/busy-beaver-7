(* BSIM7_7001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2136167543809762 ops=233443661 p=12 *)
Lemma bsim_7001_00 : halts (TM_from_str "1RB0LE_1RC1RF_0RD0LF_1RE1RG_1LA1LE_1RB0RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 233443677). vm_cast_no_check (eq_refl (Some true)). Qed.
