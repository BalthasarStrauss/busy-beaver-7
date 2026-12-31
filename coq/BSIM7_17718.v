(* BSIM7_17718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25137985025 ops=22028901 p=12 *)
Lemma bsim_17718_00 : halts (TM_from_str "1RB1RD_0LC1RA_0RA1LC_1LE1LF_0RG1RB_1RE0LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22028917). vm_cast_no_check (eq_refl (Some true)). Qed.
