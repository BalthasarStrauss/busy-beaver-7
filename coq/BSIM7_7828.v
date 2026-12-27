(* BSIM7_7828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52948509225698 ops=31844096 p=12 *)
Lemma bsim_7828_00 : halts (TM_from_str "1RB0RC_0RC1LD_1RD0LE_1LE0RA_1RG1LF_1LB---_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31844112). vm_cast_no_check (eq_refl (Some true)). Qed.
