(* BSIM7_9526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228647403895002 ops=42631698 p=12 *)
Lemma bsim_9526_00 : halts (TM_from_str "1RB---_1LC1RD_1RE0RB_0RC0LF_1LD1RG_1LD0LF_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42631714). vm_cast_no_check (eq_refl (Some true)). Qed.
