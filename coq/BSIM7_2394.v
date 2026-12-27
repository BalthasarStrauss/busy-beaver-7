(* BSIM7_2394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923291779732 ops=33065193 p=12 *)
Lemma bsim_2394_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RA_1LE1LD_0LA0LC_1RF1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
