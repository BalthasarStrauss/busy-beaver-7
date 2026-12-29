(* BSIM7_14758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62424241031975 ops=21411837 p=12 *)
Lemma bsim_14758_00 : halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LE0LA_1LF1RC_0RA1LD_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21411853). vm_cast_no_check (eq_refl (Some true)). Qed.
