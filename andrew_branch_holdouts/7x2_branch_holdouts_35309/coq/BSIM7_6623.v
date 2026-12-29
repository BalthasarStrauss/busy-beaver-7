(* BSIM7_6623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906978587947404 ops=143737410 p=8 *)
Lemma bsim_6623_00 : halts (TM_from_str "1RB1LE_0RC1LF_1RD0RF_1LA0RA_0LA1LB_0LG1RA_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 143737426). vm_cast_no_check (eq_refl (Some true)). Qed.
