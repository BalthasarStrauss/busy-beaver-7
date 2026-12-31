(* BSIM7_16606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66195310755 ops=22379501 p=12 *)
Lemma bsim_16606_00 : halts (TM_from_str "1RB1RG_1LC1RA_1LD0RD_---0LE_1LF1LB_0LG0LA_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
