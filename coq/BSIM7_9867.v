(* BSIM7_9867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54277433360445 ops=43198964 p=4 *)
Lemma bsim_9867_00 : halts (TM_from_str "1RB0LF_1RC0LA_1RD0RG_1RE0RA_1LF---_1RG1LA_1RB1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 43198980). vm_cast_no_check (eq_refl (Some true)). Qed.
