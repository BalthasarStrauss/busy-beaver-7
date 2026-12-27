(* BSIM7_10362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133452933119934 ops=44137540 p=10 *)
Lemma bsim_10362_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LA1RB_0RE1RG_1RC0LB_1LA0LF_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44137556). vm_cast_no_check (eq_refl (Some true)). Qed.
