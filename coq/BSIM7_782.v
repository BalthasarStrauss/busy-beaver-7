(* BSIM7_782.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127746726410243 ops=42569756 p=12 *)
Lemma bsim_782_00 : halts (TM_from_str "1RB0RE_1RC1RF_1RD0LA_1LE0LD_1RA0LD_1RG---_0LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42569772). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163506876125 ops=42570279 p=12 *)
Lemma bsim_782_01 : halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1LE1RB_1LA1LB_1RB0RF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163555078315 ops=42570279 p=12 *)
Lemma bsim_782_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LE0RD_1LF1LB_1LD1RB_1RA0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
