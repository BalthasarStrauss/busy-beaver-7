(* BSIM7_13570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29902551880 ops=21437704 p=12 *)
Lemma bsim_13570_00 : halts (TM_from_str "1RB1LA_1LC0RE_1LF1LD_1RE1LB_0RG0RC_0LA0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21437720). vm_cast_no_check (eq_refl (Some true)). Qed.
