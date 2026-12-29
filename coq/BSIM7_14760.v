(* BSIM7_14760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66039631144570 ops=21586148 p=12 *)
Lemma bsim_14760_00 : halts (TM_from_str "1RB1RG_0RC0RA_1RD1LF_1LE1LG_1LF0LD_0LA---_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21586164). vm_cast_no_check (eq_refl (Some true)). Qed.
