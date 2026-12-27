(* BSIM7_9187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84442789411273 ops=36130850 p=12 *)
Lemma bsim_9187_00 : halts (TM_from_str "1RB1LB_1LB1LC_1LD0RC_1RE1LF_0LA1RC_---1RG_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36130866). vm_cast_no_check (eq_refl (Some true)). Qed.
