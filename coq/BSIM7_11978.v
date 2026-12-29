(* BSIM7_11978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891101860942 ops=26154514 p=12 *)
Lemma bsim_11978_00 : halts (TM_from_str "1RB0LC_0RC0RE_0LD0LB_0RE1LE_1LF0RG_1LA---_1RG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26154530). vm_cast_no_check (eq_refl (Some true)). Qed.
