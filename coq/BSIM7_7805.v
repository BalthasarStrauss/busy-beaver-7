(* BSIM7_7805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87051552673285 ops=31039047 p=10 *)
Lemma bsim_7805_00 : halts (TM_from_str "1RB1LE_1LC0RF_1LG1LD_0LE1RG_1RE1LB_0RB1RF_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31039063). vm_cast_no_check (eq_refl (Some true)). Qed.
