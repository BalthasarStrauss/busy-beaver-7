(* BSIM7_6478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47551252717 ops=137076708 p=10 *)
Lemma bsim_6478_00 : halts (TM_from_str "1RB0LG_0LC0RD_0LD1LC_1RE0RB_1RF1RG_0LF1RA_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 137076724). vm_cast_no_check (eq_refl (Some true)). Qed.
