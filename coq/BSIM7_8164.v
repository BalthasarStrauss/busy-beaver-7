(* BSIM7_8164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105323002880 ops=37408420 p=12 *)
Lemma bsim_8164_00 : halts (TM_from_str "1RB0LF_1RC1RE_1LD1RB_---1LC_0RB1LA_1LB1LG_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37408436). vm_cast_no_check (eq_refl (Some true)). Qed.
