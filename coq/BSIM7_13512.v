(* BSIM7_13512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94212820866141 ops=23859866 p=12 *)
Lemma bsim_13512_00 : halts (TM_from_str "1RB1LG_0RC0RA_1LD1LC_1LE1LC_0LF0LC_1RG0LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23859882). vm_cast_no_check (eq_refl (Some true)). Qed.
