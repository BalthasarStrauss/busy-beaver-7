(* BSIM7_17202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15299833431460 ops=24027261 p=11 *)
Lemma bsim_17202_00 : halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RE0LD_1LE0LA_0RA1RF_---0RE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 24027277). vm_cast_no_check (eq_refl (Some true)). Qed.
