(* BSIM7_18532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8831861420529 ops=21402827 p=12 *)
Lemma bsim_18532_00 : halts (TM_from_str "1RB0RE_1LC0RC_1RB0LD_1RE0LC_1RF---_1LF0RG_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21402843). vm_cast_no_check (eq_refl (Some true)). Qed.
