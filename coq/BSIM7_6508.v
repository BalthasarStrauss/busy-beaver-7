(* BSIM7_6508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215804 ops=23042101 p=12 *)
Lemma bsim_6508_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LE0RD_---1LB_1LF1LE_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
