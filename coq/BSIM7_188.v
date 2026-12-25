(* BSIM7_188.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=591390959053680 ops=98450262 p=12 *)
Lemma bsim_188_00 : halts (TM_from_str "1RB1LF_1RC---_1RD0RB_0RE0RG_1LF0LG_0LA0LF_0RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98450278). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=538755658308416 ops=99887012 p=12 *)
Lemma bsim_188_01 : halts (TM_from_str "1RB1LC_1LC---_1LF1RD_0RC0RE_1RD0RG_0LA0LF_0LG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 99887028). vm_cast_no_check (eq_refl (Some true)). Qed.
