(* BSIM7_8633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52491939031914 ops=34839168 p=12 *)
Lemma bsim_8633_00 : halts (TM_from_str "1RB1LF_0RC1RE_1RD1LC_1RE0RB_1LA0RG_0LA0LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34839184). vm_cast_no_check (eq_refl (Some true)). Qed.
