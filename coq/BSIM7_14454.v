(* BSIM7_14454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58043058012 ops=23794977 p=12 *)
Lemma bsim_14454_00 : halts (TM_from_str "1RB0LC_1LC0LF_1LD0RA_1LE0LC_1RF1LB_---1RG_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23794993). vm_cast_no_check (eq_refl (Some true)). Qed.
