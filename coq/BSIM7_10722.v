(* BSIM7_10722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=266951706852240 ops=44904158 p=12 *)
Lemma bsim_10722_00 : halts (TM_from_str "1RB---_1RC0RA_1RD0LB_1RE1RD_1LF0RG_1LD0LF_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44904174). vm_cast_no_check (eq_refl (Some true)). Qed.
