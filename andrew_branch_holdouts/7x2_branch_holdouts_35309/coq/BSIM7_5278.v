(* BSIM7_5278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148100373137 ops=87855103 p=10 *)
Lemma bsim_5278_00 : halts (TM_from_str "1RB0LF_1LC0RC_0LA1LD_1RE---_0RB1RE_1RG1LF_1LD0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855119). vm_cast_no_check (eq_refl (Some true)). Qed.
