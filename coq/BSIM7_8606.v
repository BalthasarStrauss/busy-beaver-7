(* BSIM7_8606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58380005111809 ops=31690030 p=6 *)
Lemma bsim_8606_00 : halts (TM_from_str "1RB1LB_1RC1LF_1LD1RE_0RE1RD_1LF1RG_0LB0LF_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31690046). vm_cast_no_check (eq_refl (Some true)). Qed.
