(* BSIM7_3251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623449059003 ops=31518093 p=7 *)
Lemma bsim_3251_00 : halts (TM_from_str "1RB0LF_1RC1RC_0RD1LE_0LE0LC_1LA0RE_0LC1LG_0RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
