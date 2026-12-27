(* BSIM7_7206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88422249979112 ops=36312912 p=12 *)
Lemma bsim_7206_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD0LC_0RB0LC_1RF0RE_0RA0RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36312928). vm_cast_no_check (eq_refl (Some true)). Qed.
