(* BSIM7_18713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29021566406683 ops=24393087 p=12 *)
Lemma bsim_18713_00 : halts (TM_from_str "1RB1LF_1RC1RG_1LD0RG_---0RE_0RE1LF_0LA0LF_1RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24393103). vm_cast_no_check (eq_refl (Some true)). Qed.
