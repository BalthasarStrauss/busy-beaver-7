(* BSIM7_9214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59003379345569 ops=40752801 p=12 *)
Lemma bsim_9214_00 : halts (TM_from_str "1RB0LG_0RC1RB_1RD0RC_0RE0LB_0LF---_1LG1RF_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40752817). vm_cast_no_check (eq_refl (Some true)). Qed.
