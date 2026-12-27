(* BSIM7_9257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189512895846 ops=41524603 p=12 *)
Lemma bsim_9257_00 : halts (TM_from_str "1RB1RE_0LC1RD_1RA1LB_0RA0LE_0LG1LF_1LD0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41524619). vm_cast_no_check (eq_refl (Some true)). Qed.
