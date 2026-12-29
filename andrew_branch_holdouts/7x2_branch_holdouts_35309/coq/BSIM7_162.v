(* BSIM7_162.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15896250506 ops=478985 p=10 *)
Lemma bsim_162_00 : halts (TM_from_str "1RB0LC_0RC1RD_1LA0RC_1LE1LC_---1LF_1LE0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479001). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15896250510 ops=478986 p=10 *)
Lemma bsim_162_01 : halts (TM_from_str "1RB0LC_0RC1RD_1LA0RC_1LE1LC_---1LF_0LD0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479002). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15896250510 ops=478986 p=10 *)
Lemma bsim_162_02 : halts (TM_from_str "1RB0LC_0RC1RD_1LA0RC_1LE1LC_---1LF_1LD0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479002). vm_cast_no_check (eq_refl (Some true)). Qed.
