(* BSIM7_6177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=338094846499458 ops=33187586 p=12 *)
Lemma bsim_6177_00 : halts (TM_from_str "1RB0RG_1RC1RA_1LD0LF_1RE0LD_0RC0RB_1LD1RD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33187602). vm_cast_no_check (eq_refl (Some true)). Qed.
