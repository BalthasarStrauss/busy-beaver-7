(* BSIM7_10630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27257131076876 ops=31694426 p=12 *)
Lemma bsim_10630_00 : halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RG1RE_1LE1RF_0RF0RC_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31694442). vm_cast_no_check (eq_refl (Some true)). Qed.
