(* BSIM7_4625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77155385042724 ops=20097137 p=12 *)
Lemma bsim_4625_00 : halts (TM_from_str "1RB0LA_0RC---_1LD0RF_1LD0LE_1LF0LG_0LA1LB_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20097153). vm_cast_no_check (eq_refl (Some true)). Qed.
