(* BSIM7_13422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74301700854456 ops=35220539 p=7 *)
Lemma bsim_13422_00 : halts (TM_from_str "1RB0LG_0RC0RG_0LD1LF_1LE1LD_0LA0LC_0RB---_1LD0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35220555). vm_cast_no_check (eq_refl (Some true)). Qed.
