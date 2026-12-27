(* BSIM7_10570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648592737628 ops=24460645 p=12 *)
Lemma bsim_10570_00 : halts (TM_from_str "1RB---_0LB0LC_1LD1LF_1RE1RF_0RG1RA_1RE0LF_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24460661). vm_cast_no_check (eq_refl (Some true)). Qed.
