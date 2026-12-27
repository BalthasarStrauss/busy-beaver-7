(* BSIM7_6794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22292473622518 ops=21082872 p=12 *)
Lemma bsim_6794_00 : halts (TM_from_str "1RB0RA_0LC0RA_1LE0RD_1LB---_0LF0LG_1LA1RA_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21082888). vm_cast_no_check (eq_refl (Some true)). Qed.
