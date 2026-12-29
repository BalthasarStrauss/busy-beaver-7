(* BSIM7_13837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1203613110867 ops=22489413 p=12 *)
Lemma bsim_13837_00 : halts (TM_from_str "1RB0RC_1LC1LD_1RE0RB_0LB0LD_1RG1LF_---1LE_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22489429). vm_cast_no_check (eq_refl (Some true)). Qed.
