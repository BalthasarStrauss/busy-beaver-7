(* BSIM7_6469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35532849095 ops=32661386 p=6 *)
Lemma bsim_6469_00 : halts (TM_from_str "1RB0RC_1LC1RF_1LD0LC_0RE0LD_1RA0LF_1RD0RG_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32661402). vm_cast_no_check (eq_refl (Some true)). Qed.
