(* BSIM7_10696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34180555826 ops=44701575 p=6 *)
Lemma bsim_10696_00 : halts (TM_from_str "1RB0LC_0LC0RG_1LE0RD_1LC0RF_1RC0LA_1LD1RA_---1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44701591). vm_cast_no_check (eq_refl (Some true)). Qed.
