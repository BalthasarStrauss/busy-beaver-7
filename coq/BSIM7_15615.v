(* BSIM7_15615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52406402021 ops=26806900 p=12 *)
Lemma bsim_15615_00 : halts (TM_from_str "1RB1RG_1RC1RD_0LD0RB_---0LE_0LF1LE_0RB1LG_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26806916). vm_cast_no_check (eq_refl (Some true)). Qed.
