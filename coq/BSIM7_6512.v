(* BSIM7_6512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22512272259514 ops=23158750 p=12 *)
Lemma bsim_6512_00 : halts (TM_from_str "1RB0RD_1RC0RA_0LD0RD_1RA1LE_0LG1LF_0RF0LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23158766). vm_cast_no_check (eq_refl (Some true)). Qed.
