(* BSIM7_3241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67732139243 ops=28928230 p=12 *)
Lemma bsim_3241_00 : halts (TM_from_str "1RB1LG_1RC1RG_1LD0RB_0LF1LE_---0RF_0LA1LF_1RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28928246). vm_cast_no_check (eq_refl (Some true)). Qed.
