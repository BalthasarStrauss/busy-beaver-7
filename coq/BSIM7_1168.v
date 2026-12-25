(* BSIM7_1168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46531484509813 ops=21131323 p=12 *)
Lemma bsim_1168_00 : halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1RE1RD_1LB0LF_0LE1LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21131339). vm_cast_no_check (eq_refl (Some true)). Qed.
