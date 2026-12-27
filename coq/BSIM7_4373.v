(* BSIM7_4373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57698495796094 ops=34816140 p=12 *)
Lemma bsim_4373_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LF0RD_0RB0RE_0LF0RG_1RD0LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34816156). vm_cast_no_check (eq_refl (Some true)). Qed.
