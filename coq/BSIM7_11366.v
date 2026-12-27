(* BSIM7_11366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228902172251937 ops=47045872 p=12 *)
Lemma bsim_11366_00 : halts (TM_from_str "1RB0LG_1LC1RC_0LE1LD_1LA0RD_0RA1LF_1LE1LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47045888). vm_cast_no_check (eq_refl (Some true)). Qed.
