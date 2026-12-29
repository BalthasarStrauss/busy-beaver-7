(* BSIM7_11631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68511545381103 ops=42326995 p=12 *)
Lemma bsim_11631_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD0RE_1LD0LA_---1LF_1LA0LF_0LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42327011). vm_cast_no_check (eq_refl (Some true)). Qed.
