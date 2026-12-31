(* BSIM7_15825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038078222144 ops=27508361 p=12 *)
Lemma bsim_15825_00 : halts (TM_from_str "1RB0RG_1RC0RF_0LD0LA_---1LE_1LG0LF_0LE1LF_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27508377). vm_cast_no_check (eq_refl (Some true)). Qed.
