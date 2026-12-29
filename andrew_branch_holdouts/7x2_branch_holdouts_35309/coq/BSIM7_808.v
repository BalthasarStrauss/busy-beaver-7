(* BSIM7_808.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123120539177 ops=1547596 p=12 *)
Lemma bsim_808_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_1LG---_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123120539167 ops=1547596 p=12 *)
Lemma bsim_808_01 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RF_1LG---_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121179785 ops=1547596 p=12 *)
Lemma bsim_808_02 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RF_1LG---_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
