(* BSIM7_12689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65836829935446 ops=29033976 p=9 *)
Lemma bsim_12689_00 : halts (TM_from_str "1RB1LD_1RC0RC_0LD0RB_1LF1RE_1LD1LE_0LA1LG_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29033992). vm_cast_no_check (eq_refl (Some true)). Qed.
