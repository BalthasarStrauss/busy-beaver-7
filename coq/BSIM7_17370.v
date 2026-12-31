(* BSIM7_17370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907566041441 ops=24334450 p=4 *)
Lemma bsim_17370_00 : halts (TM_from_str "1RB0LE_1RC0LF_1RD0RE_1LA1RG_1RA1LF_1RB1LB_1LA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24334466). vm_cast_no_check (eq_refl (Some true)). Qed.
