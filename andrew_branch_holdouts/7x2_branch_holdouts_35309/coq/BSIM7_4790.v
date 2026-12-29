(* BSIM7_4790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17904873963696 ops=63724520 p=6 *)
Lemma bsim_4790_00 : halts (TM_from_str "1RB0RC_1RC0RG_0RD0LC_1LE1RF_1LC---_0RE0RA_0RB1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 63724536). vm_cast_no_check (eq_refl (Some true)). Qed.
