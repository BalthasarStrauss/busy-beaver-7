(* BSIM7_18240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52247760621 ops=22292969 p=12 *)
Lemma bsim_18240_00 : halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_1RA1LA_0LG1LF_0RG0LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.
