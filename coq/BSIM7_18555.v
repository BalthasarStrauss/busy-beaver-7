(* BSIM7_18555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668950624 ops=23519284 p=12 *)
Lemma bsim_18555_00 : halts (TM_from_str "1RB1LA_1LC1RD_---1RA_0LC0LE_1RF1LD_1RG1RC_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519300). vm_cast_no_check (eq_refl (Some true)). Qed.
