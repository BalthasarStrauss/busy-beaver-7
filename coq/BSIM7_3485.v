(* BSIM7_3485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20108336435732 ops=22698919 p=7 *)
Lemma bsim_3485_00 : halts (TM_from_str "1RB1LE_1LC0RF_---0LD_1LE1LG_1LA0LA_1RB1RF_1LD0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22698935). vm_cast_no_check (eq_refl (Some true)). Qed.
