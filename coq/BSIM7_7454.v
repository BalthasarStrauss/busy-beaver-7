(* BSIM7_7454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3692467929335 ops=22407496 p=12 *)
Lemma bsim_7454_00 : halts (TM_from_str "1RB0RF_1LC1LD_1RB0LB_1LE0LE_1RD0LF_1RG1RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22407512). vm_cast_no_check (eq_refl (Some true)). Qed.
