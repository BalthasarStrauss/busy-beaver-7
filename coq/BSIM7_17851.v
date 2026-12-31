(* BSIM7_17851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42296068327239 ops=24942720 p=12 *)
Lemma bsim_17851_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD1LA_0LA1LD_0LC0RF_1RG0LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24942736). vm_cast_no_check (eq_refl (Some true)). Qed.
