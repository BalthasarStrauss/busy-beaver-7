(* BSIM7_12200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27731594493772 ops=36899542 p=9 *)
Lemma bsim_12200_00 : halts (TM_from_str "1RB1LA_1LA0RC_1LD0LC_1RF0LE_1LC1LG_0RA0RD_1RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36899558). vm_cast_no_check (eq_refl (Some true)). Qed.
