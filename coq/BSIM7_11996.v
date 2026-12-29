(* BSIM7_11996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90293360414 ops=27777149 p=12 *)
Lemma bsim_11996_00 : halts (TM_from_str "1RB0LB_1RC0LE_1RD0RE_1LD0LA_0LF1RG_1RG1RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27777165). vm_cast_no_check (eq_refl (Some true)). Qed.
