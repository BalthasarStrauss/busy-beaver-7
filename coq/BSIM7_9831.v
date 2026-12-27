(* BSIM7_9831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=556238149642902 ops=43077013 p=12 *)
Lemma bsim_9831_00 : halts (TM_from_str "1RB1LG_0RC0RE_0RD---_1RE0RA_1LF0RG_1LD0LF_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43077029). vm_cast_no_check (eq_refl (Some true)). Qed.
