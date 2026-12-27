(* BSIM7_10720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305087652497732 ops=44904158 p=12 *)
Lemma bsim_10720_00 : halts (TM_from_str "1RB---_1RC0RA_1LD0LB_1RE1RD_1LF0RG_1LD0LF_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44904174). vm_cast_no_check (eq_refl (Some true)). Qed.
