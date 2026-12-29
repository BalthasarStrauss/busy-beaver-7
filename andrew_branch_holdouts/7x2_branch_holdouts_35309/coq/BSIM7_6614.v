(* BSIM7_6614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12282518844 ops=143045821 p=12 *)
Lemma bsim_6614_00 : halts (TM_from_str "1RB1RF_1RC---_1RD0LD_1RE0LF_0LA0RE_1RG1LD_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 143045837). vm_cast_no_check (eq_refl (Some true)). Qed.
