(* BSIM7_13538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43584039038 ops=26345210 p=6 *)
Lemma bsim_13538_00 : halts (TM_from_str "1RB1LE_0RC1RC_1LD0RB_1LE1LF_0LA0LB_0LE1RG_---0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26345226). vm_cast_no_check (eq_refl (Some true)). Qed.
