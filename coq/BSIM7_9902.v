(* BSIM7_9902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47406045348 ops=43278611 p=12 *)
Lemma bsim_9902_00 : halts (TM_from_str "1RB0LB_1LC1LE_---1LD_0LE1LA_1RF0LE_0RG0LF_1RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43278627). vm_cast_no_check (eq_refl (Some true)). Qed.
