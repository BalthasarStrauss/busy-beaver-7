(* BSIM7_17151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58043058008 ops=23794923 p=12 *)
Lemma bsim_17151_00 : halts (TM_from_str "1RB0LF_1RC0RA_1LD1RG_---1LE_0LF0LB_1LG0RA_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23794939). vm_cast_no_check (eq_refl (Some true)). Qed.
