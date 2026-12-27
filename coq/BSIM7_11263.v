(* BSIM7_11263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208496381877123 ops=46757587 p=12 *)
Lemma bsim_11263_00 : halts (TM_from_str "1RB1LE_0LC1LF_1LB0LD_1RE0RF_1LB---_1RG0LA_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46757603). vm_cast_no_check (eq_refl (Some true)). Qed.
