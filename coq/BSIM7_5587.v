(* BSIM7_5587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15271580286849 ops=27253121 p=12 *)
Lemma bsim_5587_00 : halts (TM_from_str "1RB---_1RC0RB_1RD1LF_0LE0RB_1LC0LF_1RA1LG_0LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27253137). vm_cast_no_check (eq_refl (Some true)). Qed.
