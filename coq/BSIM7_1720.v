(* BSIM7_1720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39217189304424 ops=25484329 p=7 *)
Lemma bsim_1720_00 : halts (TM_from_str "1RB0RA_1LC1RA_1RA1LD_0LE1LD_1LF0LA_0LC1LG_---0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25484345). vm_cast_no_check (eq_refl (Some true)). Qed.
