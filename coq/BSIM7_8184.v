(* BSIM7_8184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3684416581867 ops=38151177 p=12 *)
Lemma bsim_8184_00 : halts (TM_from_str "1RB1LE_1RC0RC_0RD0RG_0LE0LA_1LF0LD_0RD1RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38151193). vm_cast_no_check (eq_refl (Some true)). Qed.
