(* BSIM7_18339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20731865412702 ops=22892834 p=12 *)
Lemma bsim_18339_00 : halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_1LE0LA_1RB1RE_1LG1LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22892850). vm_cast_no_check (eq_refl (Some true)). Qed.
