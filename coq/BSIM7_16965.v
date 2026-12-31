(* BSIM7_16965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144246989799558 ops=23453830 p=8 *)
Lemma bsim_16965_00 : halts (TM_from_str "1RB1LF_1RC0RA_1LD0RF_0LE1LD_1RA0LC_1RA1RG_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23453846). vm_cast_no_check (eq_refl (Some true)). Qed.
