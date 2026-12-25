(* BSIM7_097.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 97) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180645413777 ops=99395060 p=12 *)
Lemma bsim_097_00 : halts (TM_from_str "1RB1RE_0RC1LC_1LD0RG_0LA0LE_0LF---_1LF0LB_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 99395076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=200866042594 ops=99505352 p=12 *)
Lemma bsim_097_01 : halts (TM_from_str "1RB1LA_0RC0RG_1LD1RC_0LE1LG_---0LF_1LA1LD_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 99505368). vm_cast_no_check (eq_refl (Some true)). Qed.
