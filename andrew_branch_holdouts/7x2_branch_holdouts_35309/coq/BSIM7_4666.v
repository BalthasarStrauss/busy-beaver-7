(* BSIM7_4666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78624771546 ops=54821978 p=12 *)
Lemma bsim_4666_00 : halts (TM_from_str "1RB---_0LC0RE_1RD1LC_1RG1RB_1LF1RE_1LE0LC_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54821994). vm_cast_no_check (eq_refl (Some true)). Qed.
