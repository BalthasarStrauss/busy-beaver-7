(* BSIM7_12243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120841680566311 ops=20180632 p=8 *)
Lemma bsim_12243_00 : halts (TM_from_str "1RB1LA_0RC0LD_1LA---_1RG1LE_0RF0LB_1LD1RE_0RA1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20180648). vm_cast_no_check (eq_refl (Some true)). Qed.
