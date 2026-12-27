(* BSIM7_9884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359427249982 ops=43262837 p=12 *)
Lemma bsim_9884_00 : halts (TM_from_str "1RB1RC_1RC---_0RD0LC_1LE1RD_1LC0RF_1RB1RG_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43262853). vm_cast_no_check (eq_refl (Some true)). Qed.
