(* BSIM7_15742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25100498003 ops=27303045 p=12 *)
Lemma bsim_15742_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RB0LG_1RF1LF_0RD0LE_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27303061). vm_cast_no_check (eq_refl (Some true)). Qed.
