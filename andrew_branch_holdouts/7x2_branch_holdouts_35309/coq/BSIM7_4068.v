(* BSIM7_4068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=82797232770 ops=42808926 p=12 *)
Lemma bsim_4068_00 : ~ halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1LE1LG_1RF0LB_0RF1RE_0LD1RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 42808942). vm_cast_no_check (eq_refl (Some false)). Qed.
