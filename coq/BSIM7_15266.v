(* BSIM7_15266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28093460818337 ops=26327118 p=12 *)
Lemma bsim_15266_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RF_0LA0RA_1LD0LG_0RE0RB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26327134). vm_cast_no_check (eq_refl (Some true)). Qed.
