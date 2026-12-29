(* BSIM7_13961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12704462076797 ops=21285225 p=12 *)
Lemma bsim_13961_00 : halts (TM_from_str "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RG---_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21285241). vm_cast_no_check (eq_refl (Some true)). Qed.
