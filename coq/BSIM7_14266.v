(* BSIM7_14266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5983075963334 ops=24482411 p=8 *)
Lemma bsim_14266_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1RD_0LE1LD_0RC1LD_---0RA_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24482427). vm_cast_no_check (eq_refl (Some true)). Qed.
