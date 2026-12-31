(* BSIM7_18490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13879851219869 ops=21432971 p=11 *)
Lemma bsim_18490_00 : halts (TM_from_str "1RB1LA_0LA0RC_0RD1LF_0RE0LA_1LE1LC_0LD1LG_---1LD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 21432987). vm_cast_no_check (eq_refl (Some true)). Qed.
