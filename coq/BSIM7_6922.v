(* BSIM7_6922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61528688787432 ops=38239137 p=12 *)
Lemma bsim_6922_00 : halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_0LE0LD_0RF1LB_0LB---_1RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38239153). vm_cast_no_check (eq_refl (Some true)). Qed.
