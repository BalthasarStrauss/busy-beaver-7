(* BSIM7_17804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184372090072 ops=21737115 p=12 *)
Lemma bsim_17804_00 : halts (TM_from_str "1RB0LG_1LC1RE_0LF1LD_1LE0LC_0RB1RB_1LA1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21737131). vm_cast_no_check (eq_refl (Some true)). Qed.
