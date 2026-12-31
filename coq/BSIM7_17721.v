(* BSIM7_17721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66216465401 ops=22379077 p=12 *)
Lemma bsim_17721_00 : halts (TM_from_str "1RB1LB_1LA1LC_0LB0RD_1LF1RE_0RC0RB_1RG0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
