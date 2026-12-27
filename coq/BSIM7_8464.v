(* BSIM7_8464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143851277359 ops=39984846 p=12 *)
Lemma bsim_8464_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_0RF1LE_1LA0LB_1RG1RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39984862). vm_cast_no_check (eq_refl (Some true)). Qed.
