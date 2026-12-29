(* BSIM7_073.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 73) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20163574479 ops=356098 p=12 *)
Lemma bsim_073_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0LF_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 356114). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20163574449 ops=356098 p=12 *)
Lemma bsim_073_01 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0RA_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 356114). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20163574409 ops=356098 p=12 *)
Lemma bsim_073_02 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0RE_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 356114). vm_cast_no_check (eq_refl (Some true)). Qed.
