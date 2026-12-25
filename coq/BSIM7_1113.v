(* BSIM7_1113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79861049092622 ops=20122919 p=12 *)
Lemma bsim_1113_00 : halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE0LD_1LF1RE_1LD0RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.
