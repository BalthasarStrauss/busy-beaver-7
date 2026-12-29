(* BSIM7_13177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88043105119174 ops=28690084 p=12 *)
Lemma bsim_13177_00 : halts (TM_from_str "1RB1RC_1RC0LF_1LC0RD_1RF0LE_1LD1LE_1RG1RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28690100). vm_cast_no_check (eq_refl (Some true)). Qed.
