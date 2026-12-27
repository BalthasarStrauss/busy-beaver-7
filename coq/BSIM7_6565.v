(* BSIM7_6565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703527250266 ops=30943983 p=12 *)
Lemma bsim_6565_00 : halts (TM_from_str "1RB0LA_1LC1RB_1LB0RD_0RG1RE_1LF1RC_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.
