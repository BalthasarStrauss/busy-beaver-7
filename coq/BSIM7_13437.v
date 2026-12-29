(* BSIM7_13437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138911146735684 ops=37307652 p=12 *)
Lemma bsim_13437_00 : halts (TM_from_str "1RB1LD_1RC1RB_1RD1RF_0LE0RC_0LA1LE_0RB0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37307668). vm_cast_no_check (eq_refl (Some true)). Qed.
