(* BSIM7_4798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113851172763258 ops=26488107 p=12 *)
Lemma bsim_4798_00 : halts (TM_from_str "1RB0LA_1RC1LE_1LD0RF_0RC1LE_0LC0LB_1RG1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26488123). vm_cast_no_check (eq_refl (Some true)). Qed.
