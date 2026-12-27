(* BSIM7_10732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122827582663 ops=44965014 p=12 *)
Lemma bsim_10732_00 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1LE0LA_0RF1LD_1RD1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44965030). vm_cast_no_check (eq_refl (Some true)). Qed.
