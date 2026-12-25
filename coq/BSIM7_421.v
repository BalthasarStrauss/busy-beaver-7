(* BSIM7_421.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=390557712813157 ops=53668837 p=12 *)
Lemma bsim_421_00 : halts (TM_from_str "1RB0RD_1RC0LF_0RD---_0RE1RD_1RF0RA_1LG0LB_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53668853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=706074359364218 ops=57206900 p=10 *)
Lemma bsim_421_01 : halts (TM_from_str "1RB0RE_1RC0RC_1LD0RF_0LE1LA_0RB0LC_0LA1RG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 57206916). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=159073395397 ops=58036137 p=12 *)
Lemma bsim_421_02 : halts (TM_from_str "1RB1LG_1RC0RD_1RD1RB_1LE1RF_0LA0LD_1LC0RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58036153). vm_cast_no_check (eq_refl (Some true)). Qed.
