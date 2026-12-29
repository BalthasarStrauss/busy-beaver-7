(* BSIM7_11759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128844539618828 ops=28866015 p=9 *)
Lemma bsim_11759_00 : halts (TM_from_str "1RB1LE_0LC0RD_0RA1LD_1LE0RB_1RD0LF_0LA1LG_0RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28866031). vm_cast_no_check (eq_refl (Some true)). Qed.
