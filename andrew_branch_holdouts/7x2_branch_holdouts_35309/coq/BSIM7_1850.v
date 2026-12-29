(* BSIM7_1850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1073432753 ops=6388530 p=12 *)
Lemma bsim_1850_00 : ~ halts (TM_from_str "1RB0RF_1LC1RB_0LD1LD_1RE0LC_0RE1RA_0RG---_1LA1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 6388546). vm_cast_no_check (eq_refl (Some false)). Qed.
