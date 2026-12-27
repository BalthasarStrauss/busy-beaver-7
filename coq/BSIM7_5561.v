(* BSIM7_5561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25097652494093 ops=24507621 p=7 *)
Lemma bsim_5561_00 : halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_1LB0LD_---0RA_1RG1RF_0RC1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24507637). vm_cast_no_check (eq_refl (Some true)). Qed.
