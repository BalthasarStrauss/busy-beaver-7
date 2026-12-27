(* BSIM7_8990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753220060094 ops=41322483 p=12 *)
Lemma bsim_8990_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1RG1RE_1LE1RF_1RA0RC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322499). vm_cast_no_check (eq_refl (Some true)). Qed.
