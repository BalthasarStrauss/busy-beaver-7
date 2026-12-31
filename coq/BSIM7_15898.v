(* BSIM7_15898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36334955218838 ops=26853788 p=10 *)
Lemma bsim_15898_00 : halts (TM_from_str "1RB1RG_0RC1LD_0LD1RE_1LB0LD_1RA0RF_0RC1RF_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26853804). vm_cast_no_check (eq_refl (Some true)). Qed.
