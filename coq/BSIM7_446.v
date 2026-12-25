(* BSIM7_446.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55471652623015 ops=34998522 p=12 *)
Lemma bsim_446_00 : halts (TM_from_str "1RB0RG_0RC0RA_1LD1LA_0LE---_0RB1LF_1LG0RD_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34998538). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116073117824 ops=43107487 p=12 *)
Lemma bsim_446_01 : halts (TM_from_str "1RB0RD_1LC1RA_1RA1LC_0LE1LD_1LF1LA_1RG1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43107503). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44256041587303 ops=45308097 p=9 *)
Lemma bsim_446_02 : halts (TM_from_str "1RB1RD_0RC---_1RD0RA_0LD0RE_1LF1LG_1LE1RF_1RC0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45308113). vm_cast_no_check (eq_refl (Some true)). Qed.
