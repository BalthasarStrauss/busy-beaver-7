(* BSIM7_13263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62721434830742 ops=40144053 p=12 *)
Lemma bsim_13263_00 : halts (TM_from_str "1RB0LE_0RC0RG_0RD1RC_1RE1RA_1LF0LA_1LA1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40144069). vm_cast_no_check (eq_refl (Some true)). Qed.
