(* BSIM7_7198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63719742253326 ops=34760039 p=12 *)
Lemma bsim_7198_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_1RE0RA_0LA0LC_1LD0LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34760055). vm_cast_no_check (eq_refl (Some true)). Qed.
