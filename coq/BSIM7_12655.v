(* BSIM7_12655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23574096059550 ops=25610654 p=12 *)
Lemma bsim_12655_00 : halts (TM_from_str "1RB0RF_0LB0RC_1RD---_0RE1RA_1LF1LB_0LG0LF_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25610670). vm_cast_no_check (eq_refl (Some true)). Qed.
