(* BSIM7_3340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62856007343542 ops=38258806 p=12 *)
Lemma bsim_3340_00 : halts (TM_from_str "1RB0RA_0LC0LF_1RA0LD_1LE0RD_1LF0LG_1LB0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38258822). vm_cast_no_check (eq_refl (Some true)). Qed.
