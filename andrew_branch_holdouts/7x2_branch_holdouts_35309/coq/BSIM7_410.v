(* BSIM7_410.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088582244 ops=744157 p=10 *)
Lemma bsim_410_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0RF_1RA0LD_1RF1LG_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088582243 ops=744157 p=10 *)
Lemma bsim_410_01 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0RF_1RA0LD_1RG1LG_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088582244 ops=744157 p=10 *)
Lemma bsim_410_02 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE1RF_1RA0LD_0RF1LG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.
