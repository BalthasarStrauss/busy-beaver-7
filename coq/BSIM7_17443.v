(* BSIM7_17443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37782717832375 ops=24467289 p=12 *)
Lemma bsim_17443_00 : halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RE1RB_0RA0LF_0LE1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24467305). vm_cast_no_check (eq_refl (Some true)). Qed.
