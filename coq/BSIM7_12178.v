(* BSIM7_12178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75212239662909 ops=32651235 p=10 *)
Lemma bsim_12178_00 : halts (TM_from_str "1RB---_0LC0LF_1LD1LC_1RE0LC_0RA1RB_1LF1RG_1RF0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32651251). vm_cast_no_check (eq_refl (Some true)). Qed.
