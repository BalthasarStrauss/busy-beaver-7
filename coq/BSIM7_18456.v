(* BSIM7_18456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7070888137678 ops=23334854 p=8 *)
Lemma bsim_18456_00 : halts (TM_from_str "1RB1LB_0LC0RD_0RA1LC_1RE1LA_1LA1RF_1RG0RE_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23334870). vm_cast_no_check (eq_refl (Some true)). Qed.
