(* BSIM7_1308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=548694471333 ops=21908678 p=12 *)
Lemma bsim_1308_00 : halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LE0RD_1LC0LE_0RG---_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21908694). vm_cast_no_check (eq_refl (Some true)). Qed.
