(* BSIM7_1093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148644423013 ops=2193905 p=12 *)
Lemma bsim_1093_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD1RB_1LE---_1LG1LF_0LE1RD_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2193921). vm_cast_no_check (eq_refl (Some true)). Qed.
