(* BSIM7_1920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407538000353 ops=7700072 p=12 *)
Lemma bsim_1920_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7700088). vm_cast_no_check (eq_refl (Some true)). Qed.
