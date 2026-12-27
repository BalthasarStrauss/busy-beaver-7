(* BSIM7_7146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1289610382593 ops=27520382 p=10 *)
Lemma bsim_7146_00 : halts (TM_from_str "1RB0RD_1RC1RG_1LA0RF_---0RE_1LE0LF_0LC1RE_0RA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27520398). vm_cast_no_check (eq_refl (Some true)). Qed.
