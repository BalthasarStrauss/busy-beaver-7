(* BSIM7_9307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100918269528434 ops=41727438 p=12 *)
Lemma bsim_9307_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LB0RD_1LE1LD_1LF1LG_0RE---_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727454). vm_cast_no_check (eq_refl (Some true)). Qed.
