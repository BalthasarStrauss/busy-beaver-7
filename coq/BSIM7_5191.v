(* BSIM7_5191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66615656199889 ops=20221551 p=12 *)
Lemma bsim_5191_00 : halts (TM_from_str "1RB0RA_1LC1LG_1LD0LB_0LE0LD_1RF1LA_1RE---_0RG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20221567). vm_cast_no_check (eq_refl (Some true)). Qed.
