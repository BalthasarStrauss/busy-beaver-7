(* BSIM7_10492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34181398334 ops=44701575 p=6 *)
Lemma bsim_10492_00 : halts (TM_from_str "1RB0LC_0LC1RG_1LE0RD_1LC0RF_1RC0LA_0LE1RA_---1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44701591). vm_cast_no_check (eq_refl (Some true)). Qed.
