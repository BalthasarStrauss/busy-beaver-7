(* BSIM7_9748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92756842360384 ops=42784624 p=12 *)
Lemma bsim_9748_00 : halts (TM_from_str "1RB1LD_1RC1RG_1LA1RE_1RF0LA_0LG0RD_0LG0RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42784640). vm_cast_no_check (eq_refl (Some true)). Qed.
