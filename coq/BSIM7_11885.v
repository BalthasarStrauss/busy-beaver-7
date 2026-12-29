(* BSIM7_11885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74695685889 ops=32413174 p=12 *)
Lemma bsim_11885_00 : halts (TM_from_str "1RB1LA_0RC1RF_0LD0LA_1RE1RE_1LC0RC_1RG0RE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413190). vm_cast_no_check (eq_refl (Some true)). Qed.
