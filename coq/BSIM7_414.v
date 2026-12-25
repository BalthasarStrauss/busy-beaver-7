(* BSIM7_414.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109882632136882 ops=50079266 p=12 *)
Lemma bsim_414_00 : halts (TM_from_str "1RB1LA_1LA1RC_0RD0RB_1LE0RG_1LF0LE_1RF0LD_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50079282). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35092222460 ops=95528586 p=12 *)
Lemma bsim_414_01 : halts (TM_from_str "1RB1RD_0RC0RD_1RD0RA_1LE0RF_0LF0LD_0LA1RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95528602). vm_cast_no_check (eq_refl (Some true)). Qed.
