(* BSIM7_14860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16321741079205 ops=22697104 p=10 *)
Lemma bsim_14860_00 : halts (TM_from_str "1RB0LC_0LC1LF_1LG0RD_1RE1RC_0LB1RC_0LA---_1LF1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22697120). vm_cast_no_check (eq_refl (Some true)). Qed.
