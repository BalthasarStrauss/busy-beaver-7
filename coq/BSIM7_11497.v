(* BSIM7_11497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44553752367410 ops=21362302 p=12 *)
Lemma bsim_11497_00 : halts (TM_from_str "1RB0RE_0LC0RG_1RA1RD_1LE1RD_0RF0LE_1LB---_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21362318). vm_cast_no_check (eq_refl (Some true)). Qed.
