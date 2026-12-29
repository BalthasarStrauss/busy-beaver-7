(* BSIM7_5249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140658839 ops=87855103 p=10 *)
Lemma bsim_5249_00 : halts (TM_from_str "1RB---_1LC1RB_0LE0LD_1RE1RF_1RB0LF_1RG1LF_0LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855119). vm_cast_no_check (eq_refl (Some true)). Qed.
