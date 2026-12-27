(* BSIM7_9874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187649867036778 ops=43227721 p=10 *)
Lemma bsim_9874_00 : halts (TM_from_str "1RB0LB_1RC0LA_1RD1LG_1LE0RE_---1RF_1RA1LF_1RA0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43227737). vm_cast_no_check (eq_refl (Some true)). Qed.
