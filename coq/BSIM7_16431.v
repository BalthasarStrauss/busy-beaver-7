(* BSIM7_16431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42680908219 ops=21815921 p=12 *)
Lemma bsim_16431_00 : halts (TM_from_str "1RB0LF_1LC1RB_0RC1LD_1LE0LA_1RF0RC_0LG0RB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815937). vm_cast_no_check (eq_refl (Some true)). Qed.
