(* BSIM7_8551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42599334394 ops=23486897 p=12 *)
Lemma bsim_8551_00 : halts (TM_from_str "1RB1LE_1RC1RF_0LD0RB_1LG1RE_1LB0LA_---1RD_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23486913). vm_cast_no_check (eq_refl (Some true)). Qed.
