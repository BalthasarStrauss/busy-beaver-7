(* BSIM7_6971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8463033080744 ops=25433496 p=12 *)
Lemma bsim_6971_00 : halts (TM_from_str "1RB---_1LC0RA_1RF0LD_0LE1LD_0LB1RE_1LB0RG_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25433512). vm_cast_no_check (eq_refl (Some true)). Qed.
