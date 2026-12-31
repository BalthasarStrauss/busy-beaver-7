(* BSIM7_17061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45500107371965 ops=21037957 p=12 *)
Lemma bsim_17061_00 : halts (TM_from_str "1RB1RG_1LB1RC_0RF1LD_1RE0LD_0RB---_1RA1LE_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21037973). vm_cast_no_check (eq_refl (Some true)). Qed.
