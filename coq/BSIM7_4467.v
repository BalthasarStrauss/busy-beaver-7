(* BSIM7_4467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69413443929755 ops=30582494 p=7 *)
Lemma bsim_4467_00 : halts (TM_from_str "1RB0LA_0RC0LE_1LD1RG_0LD1LA_1RB1RF_1RE1RC_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30582510). vm_cast_no_check (eq_refl (Some true)). Qed.
