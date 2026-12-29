(* BSIM7_7916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5364833163734257 ops=919647458 p=5 *)
Lemma bsim_7916_00 : halts (TM_from_str "1RB0LB_1LC1RD_1LA0LC_0RB0RE_0LG0RF_0RD0RG_1RA---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 919647474). vm_cast_no_check (eq_refl (Some true)). Qed.
