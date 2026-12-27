(* BSIM7_6080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=2094808586772 ops=20629565 p=6 *)
Lemma bsim_6080_00 : ~ halts (TM_from_str "1RB1LF_0RC0RG_1RD1RB_1LE0RF_0RE0LF_0LA0RE_0RA---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 20629581). vm_cast_no_check (eq_refl (Some false)). Qed.
