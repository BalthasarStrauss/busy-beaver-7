(* BSIM7_16447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45305537871 ops=21936094 p=12 *)
Lemma bsim_16447_00 : halts (TM_from_str "1RB0LB_1LC1RF_1RG1RD_1RE1LD_1LC1LF_1RA0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21936110). vm_cast_no_check (eq_refl (Some true)). Qed.
