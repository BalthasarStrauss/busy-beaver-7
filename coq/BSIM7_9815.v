(* BSIM7_9815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105322440044 ops=43021950 p=12 *)
Lemma bsim_9815_00 : halts (TM_from_str "1RB0RG_1LC1RD_0LD0LC_1LE0RA_1LF1LA_0RD---_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43021966). vm_cast_no_check (eq_refl (Some true)). Qed.
