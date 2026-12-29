(* BSIM7_14739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2530024663274 ops=25881507 p=8 *)
Lemma bsim_14739_00 : halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_0LB1LC_1RF1RA_0RA0RG_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25881523). vm_cast_no_check (eq_refl (Some true)). Qed.
