(* BSIM7_10871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203186799596818 ops=45717848 p=12 *)
Lemma bsim_10871_00 : halts (TM_from_str "1RB0LE_1LC0RB_0LD1LD_1RA0LG_---0LF_0LG1LE_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45717864). vm_cast_no_check (eq_refl (Some true)). Qed.
