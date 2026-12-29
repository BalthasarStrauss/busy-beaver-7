(* BSIM7_6684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32082744074 ops=180030447 p=8 *)
Lemma bsim_6684_00 : halts (TM_from_str "1RB0LE_0RC1RF_0LD0RA_1LA1LC_0LC1LG_1RF0LC_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 180030463). vm_cast_no_check (eq_refl (Some true)). Qed.
