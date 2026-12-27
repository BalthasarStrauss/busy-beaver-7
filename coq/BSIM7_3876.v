(* BSIM7_3876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262368621906 ops=33328632 p=12 *)
Lemma bsim_3876_00 : halts (TM_from_str "1RB1LA_1RC1RD_0LA---_1RF0RE_1LF0RA_1LG1LA_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328648). vm_cast_no_check (eq_refl (Some true)). Qed.
