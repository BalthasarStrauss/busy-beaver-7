(* BSIM7_310.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15016559929 ops=616203 p=12 *)
Lemma bsim_310_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0LG---_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 616219). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32747220410 ops=619123 p=12 *)
Lemma bsim_310_01 : halts (TM_from_str "1RB1LA_0LC0LE_1LA1RD_1RC0RD_---1LF_0LA1LG_0LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 619139). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32747220411 ops=619123 p=12 *)
Lemma bsim_310_02 : halts (TM_from_str "1RB1LA_0LC0LE_1LA1RD_1RC0RD_---1LF_0LA1LG_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 619139). vm_cast_no_check (eq_refl (Some true)). Qed.
