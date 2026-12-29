(* BSIM7_11500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140948182929 ops=21750989 p=12 *)
Lemma bsim_11500_00 : halts (TM_from_str "1RB1RC_0LA0RC_0RD0LA_1LE1RD_0LF0LG_---1LB_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21751005). vm_cast_no_check (eq_refl (Some true)). Qed.
