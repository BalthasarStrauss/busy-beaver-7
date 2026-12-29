(* BSIM7_11571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65613859253 ops=31296066 p=12 *)
Lemma bsim_11571_00 : halts (TM_from_str "1RB1RG_0LC1RA_1LE1LD_0LE0LA_1RF1LC_0LB---_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31296082). vm_cast_no_check (eq_refl (Some true)). Qed.
