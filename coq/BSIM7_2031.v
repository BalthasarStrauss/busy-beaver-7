(* BSIM7_2031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754756834959 ops=29175460 p=12 *)
Lemma bsim_2031_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LE0RD_1RA1LE_1LF1LG_0LD0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29175476). vm_cast_no_check (eq_refl (Some true)). Qed.
