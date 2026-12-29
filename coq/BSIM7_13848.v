(* BSIM7_13848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776688160455 ops=22610007 p=12 *)
Lemma bsim_13848_00 : halts (TM_from_str "1RB1LC_0RC0RB_0RD0LA_1LD1LE_0LF1RC_1RA1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22610023). vm_cast_no_check (eq_refl (Some true)). Qed.
