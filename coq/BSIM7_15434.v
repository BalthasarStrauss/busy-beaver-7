(* BSIM7_15434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72850531434 ops=26475671 p=12 *)
Lemma bsim_15434_00 : halts (TM_from_str "1RB1LD_1RC1RA_1RD0LB_0LE0LA_1LF1LE_0RG1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26475687). vm_cast_no_check (eq_refl (Some true)). Qed.
