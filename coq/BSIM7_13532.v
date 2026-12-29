(* BSIM7_13532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39599109112472 ops=25637539 p=12 *)
Lemma bsim_13532_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_1RB0LE_0LA1LD_1LD1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25637555). vm_cast_no_check (eq_refl (Some true)). Qed.
