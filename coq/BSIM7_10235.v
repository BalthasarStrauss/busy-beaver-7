(* BSIM7_10235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113351495565231 ops=43869864 p=9 *)
Lemma bsim_10235_00 : halts (TM_from_str "1RB0LA_0RC1RG_1RD0RG_0RE0LG_1LE1RF_1RA1LF_---0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 43869880). vm_cast_no_check (eq_refl (Some true)). Qed.
