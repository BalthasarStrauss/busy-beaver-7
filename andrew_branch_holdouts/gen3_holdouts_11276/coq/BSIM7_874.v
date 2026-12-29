(* BSIM7_874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100040821052268 ops=35572824 p=12 *)
Lemma bsim_874_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE0LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35572840). vm_cast_no_check (eq_refl (Some true)). Qed.
