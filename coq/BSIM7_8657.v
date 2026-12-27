(* BSIM7_8657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52701533939152 ops=40287115 p=12 *)
Lemma bsim_8657_00 : halts (TM_from_str "1RB0RD_0LC0RE_0RA1LD_0LE0RA_1RC0LF_1LF0LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40287131). vm_cast_no_check (eq_refl (Some true)). Qed.
