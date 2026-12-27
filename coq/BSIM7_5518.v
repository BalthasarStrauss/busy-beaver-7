(* BSIM7_5518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19338446759103 ops=35430328 p=12 *)
Lemma bsim_5518_00 : halts (TM_from_str "1RB1LE_0LC1RD_0RD1LD_1RE1LF_1LA0RB_---0LG_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35430344). vm_cast_no_check (eq_refl (Some true)). Qed.
