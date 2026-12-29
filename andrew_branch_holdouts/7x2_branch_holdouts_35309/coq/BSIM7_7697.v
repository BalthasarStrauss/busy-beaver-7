(* BSIM7_7697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7663273169549 ops=470902562 p=6 *)
Lemma bsim_7697_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1LF_0LC0RD_1RD---_1LG1LE_0LB0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 470902578). vm_cast_no_check (eq_refl (Some true)). Qed.
