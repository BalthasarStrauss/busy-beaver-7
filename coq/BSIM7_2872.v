(* BSIM7_2872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120402541288784 ops=35899155 p=12 *)
Lemma bsim_2872_00 : halts (TM_from_str "1RB0LB_0RC0LD_1RD0RF_1RE1LE_1LF1RG_0LB1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899171). vm_cast_no_check (eq_refl (Some true)). Qed.
