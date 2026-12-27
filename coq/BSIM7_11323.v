(* BSIM7_11323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=419673731000790 ops=46830017 p=12 *)
Lemma bsim_11323_00 : halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF0RE_1LE0LF_1RB1RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46830033). vm_cast_no_check (eq_refl (Some true)). Qed.
