(* BSIM7_12635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71242175761611 ops=22689528 p=12 *)
Lemma bsim_12635_00 : halts (TM_from_str "1RB0LA_1LC0RC_1LD1LA_1RE1RG_1RA0RF_1RD0LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22689544). vm_cast_no_check (eq_refl (Some true)). Qed.
