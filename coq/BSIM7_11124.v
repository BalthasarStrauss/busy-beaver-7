(* BSIM7_11124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186561265045108 ops=36597055 p=12 *)
Lemma bsim_11124_00 : halts (TM_from_str "1RB1RD_0RC---_1RD1RG_1LE1LF_0LA0LE_0RE1RF_0LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36597071). vm_cast_no_check (eq_refl (Some true)). Qed.
