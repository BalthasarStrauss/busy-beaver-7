(* BSIM7_6768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1456008281818 ops=35232810 p=8 *)
Lemma bsim_6768_00 : halts (TM_from_str "1RB0RF_1LC0RF_1RA0LD_1LE0RC_0LC0LD_1RD1RG_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35232826). vm_cast_no_check (eq_refl (Some true)). Qed.
