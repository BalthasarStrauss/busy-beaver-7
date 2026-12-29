(* BSIM7_3104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136558807 ops=26166416 p=12 *)
Lemma bsim_3104_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_---1RE_1RF1LE_0RC1RA_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
