(* BSIM7_6156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105116887584745 ops=30478915 p=12 *)
Lemma bsim_6156_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_---1RE_1RA1RG_0LA1LC_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30478931). vm_cast_no_check (eq_refl (Some true)). Qed.
