(* BSIM7_16718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53437424731 ops=20039886 p=12 *)
Lemma bsim_16718_00 : halts (TM_from_str "1RB1LE_0RC1LD_0RD0RF_1LE1RG_0LA0LG_1RG---_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20039902). vm_cast_no_check (eq_refl (Some true)). Qed.
