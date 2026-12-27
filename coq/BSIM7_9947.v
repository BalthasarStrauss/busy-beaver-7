(* BSIM7_9947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475186444639 ops=43481231 p=8 *)
Lemma bsim_9947_00 : halts (TM_from_str "1RB0LC_0LA0RD_1LA0RG_1RE0RG_1LA1RF_1RG---_1LB0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43481247). vm_cast_no_check (eq_refl (Some true)). Qed.
