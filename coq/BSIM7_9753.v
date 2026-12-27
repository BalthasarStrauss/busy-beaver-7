(* BSIM7_9753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124163569759 ops=42809365 p=12 *)
Lemma bsim_9753_00 : halts (TM_from_str "1RB1RC_0LC1RE_0RE1LD_1RB0LA_1RF1RC_1LG0RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42809381). vm_cast_no_check (eq_refl (Some true)). Qed.
