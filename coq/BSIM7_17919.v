(* BSIM7_17919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43100902297158 ops=22631179 p=12 *)
Lemma bsim_17919_00 : halts (TM_from_str "1RB---_1LC0RD_0RA1LD_1LE0RF_0LC0LE_0RG0LG_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22631195). vm_cast_no_check (eq_refl (Some true)). Qed.
