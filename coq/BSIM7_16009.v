(* BSIM7_16009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48884073696 ops=25112513 p=12 *)
Lemma bsim_16009_00 : halts (TM_from_str "1RB0RE_0RC0LF_1LD0LE_1LC0RG_1RA1RD_1RE1LB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.
