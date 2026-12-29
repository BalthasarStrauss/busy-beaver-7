(* BSIM7_13373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107690485059318 ops=28788720 p=10 *)
Lemma bsim_13373_00 : halts (TM_from_str "1RB0LA_1LB1RC_1RB0RD_1LE1RF_1LA0RC_1RG0RE_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28788736). vm_cast_no_check (eq_refl (Some true)). Qed.
