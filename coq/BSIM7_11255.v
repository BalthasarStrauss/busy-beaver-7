(* BSIM7_11255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52889691964100 ops=46726416 p=12 *)
Lemma bsim_11255_00 : halts (TM_from_str "1RB---_0RC1LG_1RD1RA_0RE0LE_1RF1LE_1LE0LC_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46726432). vm_cast_no_check (eq_refl (Some true)). Qed.
