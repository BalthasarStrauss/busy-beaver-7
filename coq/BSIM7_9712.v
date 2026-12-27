(* BSIM7_9712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35074239104 ops=39253417 p=8 *)
Lemma bsim_9712_00 : halts (TM_from_str "1RB---_0LC0RD_1LD0RB_1RE0LF_1RG1LB_1LE0LA_0RC0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39253433). vm_cast_no_check (eq_refl (Some true)). Qed.
