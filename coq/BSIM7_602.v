(* BSIM7_602.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171823494036 ops=58310426 p=12 *)
Lemma bsim_602_00 : halts (TM_from_str "1RB---_0RC1RD_0LD1RG_1LE0RB_1LF1LD_0LA0LE_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58310442). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104575417790 ops=58399245 p=12 *)
Lemma bsim_602_01 : halts (TM_from_str "1RB1LC_1LA0RD_1LA0RE_0LA1LA_1LF1RC_1LG0LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399261). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104519088086 ops=58399245 p=12 *)
Lemma bsim_602_02 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0RE_0LE1RB_1LF1RC_1LG0LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399261). vm_cast_no_check (eq_refl (Some true)). Qed.
