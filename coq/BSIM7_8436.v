(* BSIM7_8436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22106069285 ops=39755329 p=6 *)
Lemma bsim_8436_00 : halts (TM_from_str "1RB0LC_1LC0LG_1RD0RD_0RE1RC_1LF0LA_0LB---_1LE0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39755345). vm_cast_no_check (eq_refl (Some true)). Qed.
