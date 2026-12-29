(* BSIM7_2148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=910017672 ops=9476626 p=12 *)
Lemma bsim_2148_00 : ~ halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0RC_0LA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 9476642). vm_cast_no_check (eq_refl (Some false)). Qed.
