(* BSIM7_10733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122827582663 ops=44965014 p=12 *)
Lemma bsim_10733_00 : halts (TM_from_str "1RB1RG_0LC1RE_0RE1LD_1LC0LA_1RD1RF_---1RA_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44965030). vm_cast_no_check (eq_refl (Some true)). Qed.
