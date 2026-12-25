(* BSIM7_863.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16206532128969 ops=21297318 p=7 *)
Lemma bsim_863_00 : halts (TM_from_str "1RB0LE_0RC1RG_1LD1RB_1LA1LA_1LF0LC_1LC---_1LF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21297334). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45973658745121 ops=21313802 p=12 *)
Lemma bsim_863_01 : halts (TM_from_str "1RB0LF_0RC1RB_1RD1LD_0RE1RG_1LF0RE_1LA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21313818). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44410442683866 ops=21462937 p=12 *)
Lemma bsim_863_02 : halts (TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1RF_1LF---_1RB0LG_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462953). vm_cast_no_check (eq_refl (Some true)). Qed.
