(* BSIM7_6885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148360078834672 ops=31633916 p=12 *)
Lemma bsim_6885_00 : halts (TM_from_str "1RB1LD_0LC1RA_1LE1LA_0RG0RE_1RD0LF_1LB---_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31633932). vm_cast_no_check (eq_refl (Some true)). Qed.
