(* BSIM7_9923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101037655171737 ops=43355621 p=12 *)
Lemma bsim_9923_00 : halts (TM_from_str "1RB0RF_0RC0RB_1LD1RB_1LE0LG_0LA1LE_0LC0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43355637). vm_cast_no_check (eq_refl (Some true)). Qed.
