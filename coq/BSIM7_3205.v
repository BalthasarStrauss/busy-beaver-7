(* BSIM7_3205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=65483220723 ops=24759025 p=12 *)
Lemma bsim_3205_00 : ~ halts (TM_from_str "1RB1RD_0RC1RD_1LA0LA_0RE1LF_1LF1RC_1LG1LC_---0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24759041). vm_cast_no_check (eq_refl (Some false)). Qed.
