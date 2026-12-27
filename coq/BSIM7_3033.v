(* BSIM7_3033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23520174463 ops=33993074 p=12 *)
Lemma bsim_3033_00 : halts (TM_from_str "1RB0LB_0RC0LC_1LD0RA_0RE---_1LG1LF_0LE1LF_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33993090). vm_cast_no_check (eq_refl (Some true)). Qed.
