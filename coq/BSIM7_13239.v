(* BSIM7_13239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159909686325816 ops=36597055 p=12 *)
Lemma bsim_13239_00 : halts (TM_from_str "1RB1RD_0RC---_1RD1RG_1LE1RF_0LA0LE_0RE1LA_0LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36597071). vm_cast_no_check (eq_refl (Some true)). Qed.
