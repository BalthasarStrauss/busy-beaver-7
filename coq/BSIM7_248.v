(* BSIM7_248.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160473929582 ops=39423417 p=12 *)
Lemma bsim_248_00 : halts (TM_from_str "1RB1LC_0LC1RD_1LA1LB_1RE0RF_---0RA_1RC0RG_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39423433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104248169967358 ops=45204079 p=12 *)
Lemma bsim_248_01 : halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE0RB_0LE0LF_1LA0LG_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45204095). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683570259012 ops=48110405 p=12 *)
Lemma bsim_248_02 : halts (TM_from_str "1RB0LC_1RC1RD_0LD---_0LE1LA_0LB0RF_1RG1RE_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
