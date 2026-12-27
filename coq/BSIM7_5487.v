(* BSIM7_5487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65481156190188 ops=34869920 p=12 *)
Lemma bsim_5487_00 : halts (TM_from_str "1RB0RA_1LC0LF_0LE0RD_1LD1LB_1RA0LC_1LG0RE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34869936). vm_cast_no_check (eq_refl (Some true)). Qed.
