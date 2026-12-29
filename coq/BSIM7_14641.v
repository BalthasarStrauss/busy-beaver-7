(* BSIM7_14641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52605578122 ops=25629290 p=12 *)
Lemma bsim_14641_00 : halts (TM_from_str "1RB1LA_1LC1RF_1RG1LD_0LE0LC_1LA---_0RD1RC_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25629306). vm_cast_no_check (eq_refl (Some true)). Qed.
