(* BSIM7_2220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1017865590048 ops=31268326 p=8 *)
Lemma bsim_2220_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LD1RB_1LE0LD_1RF1LF_0RD0RA_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31268342). vm_cast_no_check (eq_refl (Some true)). Qed.
