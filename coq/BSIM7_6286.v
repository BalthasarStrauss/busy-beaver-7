(* BSIM7_6286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4867856337477 ops=24826835 p=12 *)
Lemma bsim_6286_00 : halts (TM_from_str "1RB0RA_0RC0LF_1LD1RB_1RD0RE_1RF0RA_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
