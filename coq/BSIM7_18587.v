(* BSIM7_18587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30254084287367 ops=23672328 p=12 *)
Lemma bsim_18587_00 : halts (TM_from_str "1RB---_1LC1RG_1LC0RD_1RG1RE_1LF1RA_0LD0LF_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23672344). vm_cast_no_check (eq_refl (Some true)). Qed.
