(* BSIM7_13975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108122170682 ops=22478878 p=12 *)
Lemma bsim_13975_00 : halts (TM_from_str "1RB0RF_1LC1RD_0RA1LD_0LE1LF_1RC1LD_0RG0LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
