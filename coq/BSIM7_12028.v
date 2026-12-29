(* BSIM7_12028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66459381072156 ops=31678289 p=12 *)
Lemma bsim_12028_00 : halts (TM_from_str "1RB0RG_1LC1LE_1LF0RD_1RA0LE_1LB1RA_1LD---_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31678305). vm_cast_no_check (eq_refl (Some true)). Qed.
