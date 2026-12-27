(* BSIM7_2110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152892475980 ops=29960679 p=12 *)
Lemma bsim_2110_00 : halts (TM_from_str "1RB1LF_1RC0LG_1LD0RC_0LA1LE_1LG1LB_---0LB_1LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29960695). vm_cast_no_check (eq_refl (Some true)). Qed.
