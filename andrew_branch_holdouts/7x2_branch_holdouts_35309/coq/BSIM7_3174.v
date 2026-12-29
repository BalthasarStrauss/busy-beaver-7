(* BSIM7_3174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45847861274 ops=26271468 p=12 *)
Lemma bsim_3174_00 : halts (TM_from_str "1RB1LD_0LC0LE_1RF1RD_1LA0RC_1LB1RA_0RG---_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26271484). vm_cast_no_check (eq_refl (Some true)). Qed.
