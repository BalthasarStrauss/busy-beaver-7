(* BSIM7_3191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70636211793 ops=22751675 p=6 *)
Lemma bsim_3191_00 : halts (TM_from_str "1RB0LE_0LC1LC_1RA1RD_1LE0RE_1RF1LB_---1RG_0RB0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22751691). vm_cast_no_check (eq_refl (Some true)). Qed.
