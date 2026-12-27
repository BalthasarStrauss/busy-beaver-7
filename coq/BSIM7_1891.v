(* BSIM7_1891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54104834597401 ops=27310906 p=12 *)
Lemma bsim_1891_00 : halts (TM_from_str "1RB0LC_0RC1RG_1LD1RB_1RE0LA_---1LF_1LA1LF_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27310922). vm_cast_no_check (eq_refl (Some true)). Qed.
