(* BSIM7_6711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=938249855260323 ops=184547855 p=12 *)
Lemma bsim_6711_00 : halts (TM_from_str "1RB1RA_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 184547871). vm_cast_no_check (eq_refl (Some true)). Qed.
