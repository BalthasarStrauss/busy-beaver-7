(* BSIM7_12271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36607819449 ops=23227628 p=12 *)
Lemma bsim_12271_00 : halts (TM_from_str "1RB1RB_1LC0RC_0LE1RD_---1LE_1RA0LF_1LC1RG_0RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
