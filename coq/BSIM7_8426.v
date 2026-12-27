(* BSIM7_8426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124432607807 ops=39740276 p=10 *)
Lemma bsim_8426_00 : halts (TM_from_str "1RB1LF_1RC1RE_1LD1LC_1RE0RB_1LA1RB_1LG0LG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39740292). vm_cast_no_check (eq_refl (Some true)). Qed.
