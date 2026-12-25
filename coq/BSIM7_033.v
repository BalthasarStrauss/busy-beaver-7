(* BSIM7_033.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 33) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106391917964 ops=36313522 p=10 *)
Lemma bsim_033_00 : halts (TM_from_str "1RB0RF_1LC0RF_1LD0LB_1RE0LG_1LA1RE_1LB1RA_0LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313538). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=110053835735204 ops=36494000 p=12 *)
Lemma bsim_033_01 : halts (TM_from_str "1RB0RB_1LC1LB_1RC0LD_1LE0RG_1LF1LA_0LG---_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36494016). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22415242155 ops=36743609 p=10 *)
Lemma bsim_033_02 : halts (TM_from_str "1RB1LA_1RC1LD_1LA0RE_0LF0LA_0RG0RD_0RC---_1LD1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36743625). vm_cast_no_check (eq_refl (Some true)). Qed.
