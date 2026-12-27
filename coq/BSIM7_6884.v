(* BSIM7_6884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656199404563 ops=31518093 p=7 *)
Lemma bsim_6884_00 : halts (TM_from_str "1RB0LF_0LC1RD_1LA0RC_0RE1LC_0LC0LD_0LD1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
