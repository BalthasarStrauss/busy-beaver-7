(* BSIM7_6584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=711198838284778 ops=124157239 p=12 *)
Lemma bsim_6584_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 124157255). vm_cast_no_check (eq_refl (Some true)). Qed.
