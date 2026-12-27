(* BSIM7_11244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37695045470 ops=46685304 p=8 *)
Lemma bsim_11244_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_0LE0RA_0LB0RG_0RE1RC_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46685320). vm_cast_no_check (eq_refl (Some true)). Qed.
