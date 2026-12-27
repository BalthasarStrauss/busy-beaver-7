(* BSIM7_6497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25903331809039 ops=21832057 p=4 *)
Lemma bsim_6497_00 : halts (TM_from_str "1RB1LF_0LC---_1LF1LD_1LE0LD_1RA0RG_1RE0LC_0RF1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 21832073). vm_cast_no_check (eq_refl (Some true)). Qed.
