(* BSIM7_10139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41097314802172 ops=31928352 p=12 *)
Lemma bsim_10139_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0LF1LE_1RB0LG_1LA1RF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31928368). vm_cast_no_check (eq_refl (Some true)). Qed.
