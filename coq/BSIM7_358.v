(* BSIM7_358.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=571559486501541 ops=77641477 p=12 *)
Lemma bsim_358_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_1LE0RB_1RF1RC_1LG1LD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77641493). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=443777362879 ops=89672962 p=12 *)
Lemma bsim_358_01 : halts (TM_from_str "1RB1LD_1LC0RF_0LD1LD_1LE0RE_1RB0LA_---0RG_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 89672978). vm_cast_no_check (eq_refl (Some true)). Qed.
