(* BSIM7_7800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11692799168359949 ops=477105662 p=12 *)
Lemma bsim_7800_00 : halts (TM_from_str "1RB0RA_1LC0RA_---1LD_1LE0LB_0LF0LD_1LG0RD_1RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477105678). vm_cast_no_check (eq_refl (Some true)). Qed.
