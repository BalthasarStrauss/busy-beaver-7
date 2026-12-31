(* BSIM7_16056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21985198474 ops=21347051 p=10 *)
Lemma bsim_16056_00 : halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1RE1LD_1LF1RB_0RC1LE_1RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21347067). vm_cast_no_check (eq_refl (Some true)). Qed.
