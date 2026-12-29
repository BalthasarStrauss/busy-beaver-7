(* BSIM7_14818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39334431238755 ops=26030159 p=12 *)
Lemma bsim_14818_00 : halts (TM_from_str "1RB0RC_1LA0LD_0RF1RD_1LE1RA_0LC0LE_1RA0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26030175). vm_cast_no_check (eq_refl (Some true)). Qed.
