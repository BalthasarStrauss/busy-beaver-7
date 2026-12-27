(* BSIM7_8714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=245731660068955 ops=40474162 p=12 *)
Lemma bsim_8714_00 : halts (TM_from_str "1RB1RG_1LC---_1RD0LD_1RE1LD_0RF1LC_1LG0RC_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40474178). vm_cast_no_check (eq_refl (Some true)). Qed.
