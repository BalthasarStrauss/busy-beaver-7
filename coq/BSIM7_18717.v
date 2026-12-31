(* BSIM7_18717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60390835095284 ops=24431273 p=12 *)
Lemma bsim_18717_00 : halts (TM_from_str "1RB0LC_1LC---_0LF1RD_1LA0RE_0RC1RB_1LG0RB_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24431289). vm_cast_no_check (eq_refl (Some true)). Qed.
