(* BSIM7_1505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20484005403023 ops=24339002 p=10 *)
Lemma bsim_1505_00 : halts (TM_from_str "1RB1LF_1RC1RB_0LD0RB_---1LE_1LD0LA_1RC0LG_0LA1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24339018). vm_cast_no_check (eq_refl (Some true)). Qed.
