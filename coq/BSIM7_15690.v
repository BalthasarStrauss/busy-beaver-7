(* BSIM7_15690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46648045670431 ops=27139717 p=12 *)
Lemma bsim_15690_00 : halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1RA0LB_0RF1LD_1LE1RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
