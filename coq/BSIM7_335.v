(* BSIM7_335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=740683104884 ops=68787673 p=12 *)
Lemma bsim_335_00 : halts (TM_from_str "1RB1LA_0RC0RE_1LD1RG_0LA0LE_1RF0RG_---1RC_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68787689). vm_cast_no_check (eq_refl (Some true)). Qed.
