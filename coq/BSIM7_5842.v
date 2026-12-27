(* BSIM7_5842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65334552097175 ops=34790581 p=10 *)
Lemma bsim_5842_00 : halts (TM_from_str "1RB1LB_1RC1LE_1LD0LA_---1LC_1RF0LB_0RA0RG_1RF1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34790597). vm_cast_no_check (eq_refl (Some true)). Qed.
