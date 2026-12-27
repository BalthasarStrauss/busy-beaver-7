(* BSIM7_7386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443594 ops=20760798 p=12 *)
Lemma bsim_7386_00 : halts (TM_from_str "1RB0RE_1LC1LB_0LF1LD_1RA0LG_1LA0RE_0RD1LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
