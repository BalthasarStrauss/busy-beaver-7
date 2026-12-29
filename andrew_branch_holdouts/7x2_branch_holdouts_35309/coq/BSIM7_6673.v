(* BSIM7_6673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2443691693468471 ops=178086798 p=12 *)
Lemma bsim_6673_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA1RE_1LB0RF_0RG---_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 178086814). vm_cast_no_check (eq_refl (Some true)). Qed.
