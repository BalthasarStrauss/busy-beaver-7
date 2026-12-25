(* BSIM7_798.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101986779635469 ops=23228703 p=8 *)
Lemma bsim_798_00 : halts (TM_from_str "1RB0LF_1RC1LG_0RD1RA_1LE0RE_0LA0RA_---1LG_0RC0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23228719). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58826863095 ops=23789103 p=12 *)
Lemma bsim_798_01 : halts (TM_from_str "1RB0LF_1RC1RA_0LD0RB_0LE1LD_1LA0LG_0RC0RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23789119). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2368126301452 ops=23847431 p=12 *)
Lemma bsim_798_02 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_1LE1RA_0LF1RA_1LA1LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23847447). vm_cast_no_check (eq_refl (Some true)). Qed.
