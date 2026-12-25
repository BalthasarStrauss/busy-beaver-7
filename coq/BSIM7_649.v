(* BSIM7_649.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4774843258981 ops=27435165 p=4 *)
Lemma bsim_649_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0RD0LB_1RB1RF_0RB0RD_0RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27435181). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8425419633186 ops=27569267 p=12 *)
Lemma bsim_649_01 : halts (TM_from_str "1RB0RG_1RC1RA_0LD1LC_1RF0LE_1RB1LD_0RB1RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27569283). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25372943489 ops=27626600 p=8 *)
Lemma bsim_649_02 : halts (TM_from_str "1RB---_1LB0RC_0RF1LD_1LE1LA_1RB0LC_0LD0RG_1RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27626616). vm_cast_no_check (eq_refl (Some true)). Qed.
