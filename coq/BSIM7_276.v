(* BSIM7_276.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702633650194 ops=21242194 p=8 *)
Lemma bsim_276_00 : halts (TM_from_str "1RB1LF_0LC1RD_1LA0RD_1LB0RE_0LB1RE_1LG0LA_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427203035020 ops=48743248 p=12 *)
Lemma bsim_276_01 : halts (TM_from_str "1RB1LC_1LA0RG_0LD---_0LE1LA_0LF1RE_1LA0RA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
