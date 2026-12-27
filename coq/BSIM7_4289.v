(* BSIM7_4289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12653467131627 ops=23288847 p=12 *)
Lemma bsim_4289_00 : halts (TM_from_str "1RB0RE_1LC0RG_0LD0LD_1RE0LF_1RF0RF_1LB0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23288863). vm_cast_no_check (eq_refl (Some true)). Qed.
