(* BSIM7_16058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28644536637457 ops=21398304 p=12 *)
Lemma bsim_16058_00 : halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA0RA_0RF0LD_1LC---_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21398320). vm_cast_no_check (eq_refl (Some true)). Qed.
