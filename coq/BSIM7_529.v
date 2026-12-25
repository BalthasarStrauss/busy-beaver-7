(* BSIM7_529.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240730895 ops=26166763 p=12 *)
Lemma bsim_529_00 : halts (TM_from_str "1RB0LG_1LC1LD_1RD1RC_0LE0RE_1RF1LE_---1RA_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166779). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54195113517 ops=26169007 p=12 *)
Lemma bsim_529_01 : halts (TM_from_str "1RB1LA_1LC1RE_1RD1LC_1RG1LA_0RA0LF_0RD1LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169023). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72292655455 ops=26182038 p=12 *)
Lemma bsim_529_02 : halts (TM_from_str "1RB0RD_1RC---_1LA0RA_1LF1RE_0LA1LG_1LE1LG_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26182054). vm_cast_no_check (eq_refl (Some true)). Qed.
