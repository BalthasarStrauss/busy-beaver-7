(* BSIM7_1882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1953128322221 ops=7161263 p=12 *)
Lemma bsim_1882_00 : halts (TM_from_str "1RB1LB_1RC---_1RD1RG_1LE1RF_1RG1LD_0RA0LE_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7161279). vm_cast_no_check (eq_refl (Some true)). Qed.
