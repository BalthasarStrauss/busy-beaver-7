(* BSIM7_12343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84061458697 ops=31033373 p=12 *)
Lemma bsim_12343_00 : halts (TM_from_str "1RB0RB_0LC1RE_0RF1LD_1RE---_0RG1LF_1LE1LG_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033389). vm_cast_no_check (eq_refl (Some true)). Qed.
