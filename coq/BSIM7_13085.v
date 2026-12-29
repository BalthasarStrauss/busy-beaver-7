(* BSIM7_13085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89942666584 ops=35872019 p=12 *)
Lemma bsim_13085_00 : halts (TM_from_str "1RB1LA_1RC1RD_0LA0RD_1RB1LE_0RG0RF_1LD0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35872035). vm_cast_no_check (eq_refl (Some true)). Qed.
