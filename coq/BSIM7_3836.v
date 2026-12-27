(* BSIM7_3836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656114351454 ops=27162092 p=12 *)
Lemma bsim_3836_00 : halts (TM_from_str "1RB1RE_1RC0LC_0RD0RE_0LE1RG_1LF0RB_1LB0LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27162108). vm_cast_no_check (eq_refl (Some true)). Qed.
