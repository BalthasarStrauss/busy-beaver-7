(* BSIM7_252.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76710399644133 ops=29288778 p=12 *)
Lemma bsim_252_00 : halts (TM_from_str "1RB0RE_0LC0RG_1LF0LD_1RE1LC_1RA1RD_---0LA_1RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29288794). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51081272985730 ops=30283338 p=12 *)
Lemma bsim_252_01 : halts (TM_from_str "1RB---_1LC0RE_1RA0LD_1LA1LF_0RF1RG_0LC1RF_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30283354). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=179887720441429 ops=47954671 p=12 *)
Lemma bsim_252_02 : halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_1RA1LB_0RG0LD_1RA0RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47954687). vm_cast_no_check (eq_refl (Some true)). Qed.
