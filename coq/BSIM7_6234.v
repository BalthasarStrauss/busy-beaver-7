(* BSIM7_6234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464813983869 ops=37889231 p=12 *)
Lemma bsim_6234_00 : halts (TM_from_str "1RB0RF_0RC1RF_1RD1RA_1LE0LD_1RA0LD_1RA0RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37889247). vm_cast_no_check (eq_refl (Some true)). Qed.
