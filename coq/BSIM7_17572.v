(* BSIM7_17572.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17572) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23573482546 ops=24799813 p=12 *)
Lemma bsim_17572_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LE1LD_0LB0LF_1RA1LA_0RE0LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24799829). vm_cast_no_check (eq_refl (Some true)). Qed.
