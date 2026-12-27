(* BSIM7_7845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56029447036 ops=32412975 p=12 *)
Lemma bsim_7845_00 : halts (TM_from_str "1RB1RF_1LC0RC_1LE0LD_1RA1LD_0LD0LD_1RG0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.
