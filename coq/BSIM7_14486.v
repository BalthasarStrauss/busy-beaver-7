(* BSIM7_14486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63157877822 ops=25186672 p=12 *)
Lemma bsim_14486_00 : halts (TM_from_str "1RB0RE_0RC0LG_0RD1RC_1LE1LF_1LF0LB_0LA0LD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25186688). vm_cast_no_check (eq_refl (Some true)). Qed.
