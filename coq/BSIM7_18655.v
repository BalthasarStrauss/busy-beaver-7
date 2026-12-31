(* BSIM7_18655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19270217834645 ops=24209328 p=12 *)
Lemma bsim_18655_00 : halts (TM_from_str "1RB0RG_1RC0LB_0LD1RE_1RA1LB_1RF1RD_0RD1LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24209344). vm_cast_no_check (eq_refl (Some true)). Qed.
