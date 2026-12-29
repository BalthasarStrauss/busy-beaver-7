(* BSIM7_3309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56682408584792 ops=28942435 p=12 *)
Lemma bsim_3309_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_0RA1LF_1LF1RB_0LA0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28942451). vm_cast_no_check (eq_refl (Some true)). Qed.
