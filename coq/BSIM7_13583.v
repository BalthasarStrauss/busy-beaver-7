(* BSIM7_13583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39436778198 ops=20856852 p=12 *)
Lemma bsim_13583_00 : halts (TM_from_str "1RB0RG_1LC1RA_1RF1LD_1LE0RF_1LC1LA_---0RC_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20856868). vm_cast_no_check (eq_refl (Some true)). Qed.
