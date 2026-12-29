(* BSIM7_12998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80467744044727 ops=25782878 p=12 *)
Lemma bsim_12998_00 : halts (TM_from_str "1RB1RG_1RC0RC_0RD0LE_1RE1RC_1LF1RA_1LB0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25782894). vm_cast_no_check (eq_refl (Some true)). Qed.
