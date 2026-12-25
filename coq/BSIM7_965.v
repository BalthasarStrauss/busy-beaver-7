(* BSIM7_965.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22614895743 ops=25521727 p=12 *)
Lemma bsim_965_00 : halts (TM_from_str "1RB1LC_0RC0LC_1RD0LA_1LE1RC_0LA1LF_0LE0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25521743). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58834091849 ops=25878081 p=12 *)
Lemma bsim_965_01 : halts (TM_from_str "1RB0RC_0RC0RA_1RD0LG_1RE0RA_0LF---_1LA1LG_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25878097). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26279243373763 ops=25891546 p=12 *)
Lemma bsim_965_02 : halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0LD_0RC1RF_0RF0LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25891562). vm_cast_no_check (eq_refl (Some true)). Qed.
