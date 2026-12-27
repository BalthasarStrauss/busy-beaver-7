(* BSIM7_4045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17592358271184 ops=23766812 p=12 *)
Lemma bsim_4045_00 : halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_1RG1RE_1RF1LE_0RC0RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23766828). vm_cast_no_check (eq_refl (Some true)). Qed.
