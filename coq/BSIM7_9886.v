(* BSIM7_9886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359427249982 ops=43262837 p=12 *)
Lemma bsim_9886_00 : halts (TM_from_str "1RB1RF_1RC---_0RD0LC_1LE1RD_1LC0RA_1RE0RG_0LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43262853). vm_cast_no_check (eq_refl (Some true)). Qed.
