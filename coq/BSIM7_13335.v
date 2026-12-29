(* BSIM7_13335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22799697294406 ops=23697236 p=12 *)
Lemma bsim_13335_00 : halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA0LD_0RA1RF_1RF0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23697252). vm_cast_no_check (eq_refl (Some true)). Qed.
