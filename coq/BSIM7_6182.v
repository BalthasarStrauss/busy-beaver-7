(* BSIM7_6182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=441685171492904 ops=33880913 p=8 *)
Lemma bsim_6182_00 : halts (TM_from_str "1RB0RF_1RC1RE_0RD1RF_0RE---_1LA1LG_1LE0LF_0LA0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33880929). vm_cast_no_check (eq_refl (Some true)). Qed.
