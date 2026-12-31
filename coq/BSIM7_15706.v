(* BSIM7_15706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36807754769443 ops=27150422 p=12 *)
Lemma bsim_15706_00 : halts (TM_from_str "1RB1RC_0LC0RE_1RC1LD_1LA0LB_1LE1RF_1RG0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27150438). vm_cast_no_check (eq_refl (Some true)). Qed.
