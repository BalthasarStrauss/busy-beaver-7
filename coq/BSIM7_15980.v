(* BSIM7_15980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696645022714 ops=22307804 p=12 *)
Lemma bsim_15980_00 : halts (TM_from_str "1RB1LF_1RC---_1LD0RG_0LD0LE_1LB1RF_0LA1RD_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307820). vm_cast_no_check (eq_refl (Some true)). Qed.
