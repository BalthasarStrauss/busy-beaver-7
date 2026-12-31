(* BSIM7_16329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13114946380530 ops=21384460 p=6 *)
Lemma bsim_16329_00 : halts (TM_from_str "1RB0LC_1LC0RE_0LD0LC_1LA1LC_1RF0RG_0RA0RD_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21384476). vm_cast_no_check (eq_refl (Some true)). Qed.
