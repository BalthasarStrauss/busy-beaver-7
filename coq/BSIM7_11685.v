(* BSIM7_11685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34308117151 ops=20941416 p=6 *)
Lemma bsim_11685_00 : halts (TM_from_str "1RB0LE_0RC---_1LD0RC_1LE1LA_1RG0LF_1RE0LC_1LF0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20941432). vm_cast_no_check (eq_refl (Some true)). Qed.
