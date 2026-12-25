(* BSIM7_685.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4156981246014 ops=25298178 p=12 *)
Lemma bsim_685_00 : halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_0LF1LC_1RB1LB_1LA1RE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25298194). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=60316776564963 ops=25305707 p=7 *)
Lemma bsim_685_01 : halts (TM_from_str "1RB1LG_0LC0LA_0RF1LD_1RE0LB_0LA0RC_1LE0RE_1LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25305723). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=1750123257057 ops=25645432 p=12 *)
Lemma bsim_685_02 : ~ halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1LA0LG_0RE0LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 25645448). vm_cast_no_check (eq_refl (Some false)). Qed.
