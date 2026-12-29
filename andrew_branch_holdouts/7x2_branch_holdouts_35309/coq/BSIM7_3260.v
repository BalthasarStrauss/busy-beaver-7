(* BSIM7_3260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586179367146 ops=28661172 p=12 *)
Lemma bsim_3260_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD0LE_1RC0RA_1LF1RD_0LA0LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
