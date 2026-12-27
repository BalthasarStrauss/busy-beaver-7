(* BSIM7_11013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29564781857092 ops=21018445 p=12 *)
Lemma bsim_11013_00 : halts (TM_from_str "1RB1RG_1LC1RG_---1LD_1LE1LG_0LF0LE_1RF1LB_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21018461). vm_cast_no_check (eq_refl (Some true)). Qed.
