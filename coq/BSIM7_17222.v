(* BSIM7_17222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176980616 ops=21075677 p=12 *)
Lemma bsim_17222_00 : halts (TM_from_str "1RB1RC_0LC0LF_1LD1RC_0LE1LB_1RE0RC_1LG0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.
