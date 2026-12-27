(* BSIM7_8443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118530429976884 ops=39795884 p=12 *)
Lemma bsim_8443_00 : halts (TM_from_str "1RB1LE_0LC0LG_1LD0RC_1RE0LE_0LF1RC_1RD1LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39795900). vm_cast_no_check (eq_refl (Some true)). Qed.
