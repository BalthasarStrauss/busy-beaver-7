(* BSIM7_513.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58826856925 ops=23789103 p=12 *)
Lemma bsim_513_00 : halts (TM_from_str "1RB0LF_1RC1RA_0LD0RB_0LE1LD_1LA0LG_0LE0RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23789119). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52462240031 ops=23978542 p=12 *)
Lemma bsim_513_01 : halts (TM_from_str "1RB1LB_1LA0LC_0RG1LD_1RE0LF_---1RD_0RB1RC_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23978558). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7310806531134 ops=24381757 p=12 *)
Lemma bsim_513_02 : halts (TM_from_str "1RB0RE_0RC0RG_1RD1LF_1LE0LG_1RA1RC_---0LD_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24381773). vm_cast_no_check (eq_refl (Some true)). Qed.
