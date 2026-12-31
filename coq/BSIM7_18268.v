(* BSIM7_18268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3761255761845 ops=20547441 p=12 *)
Lemma bsim_18268_00 : halts (TM_from_str "1RB0RF_0LC1RD_1RG1LD_1RE0RB_0RC0LF_0LC1LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20547457). vm_cast_no_check (eq_refl (Some true)). Qed.
