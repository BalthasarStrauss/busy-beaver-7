(* BSIM7_12196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=244695990336734 ops=36185279 p=12 *)
Lemma bsim_12196_00 : halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0LB_1RF0RF_1RA1RE_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36185295). vm_cast_no_check (eq_refl (Some true)). Qed.
