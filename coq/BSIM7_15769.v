(* BSIM7_15769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23827826519 ops=20991865 p=8 *)
Lemma bsim_15769_00 : halts (TM_from_str "1RB0RC_1LC0LF_1LE0LD_1LC0LB_1RF1LG_---0RG_1RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20991881). vm_cast_no_check (eq_refl (Some true)). Qed.
