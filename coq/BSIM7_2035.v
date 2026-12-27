(* BSIM7_2035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145619651134 ops=29194090 p=12 *)
Lemma bsim_2035_00 : halts (TM_from_str "1RB1LE_1LC0RG_0LF1RD_---0LE_0LC1LB_1LG0LA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some true)). Qed.
