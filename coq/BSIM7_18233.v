(* BSIM7_18233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39177868997 ops=22278732 p=12 *)
Lemma bsim_18233_00 : halts (TM_from_str "1RB1LG_1RC1RB_1LD1RD_1LA1LE_1LD1RF_---0RC_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22278748). vm_cast_no_check (eq_refl (Some true)). Qed.
