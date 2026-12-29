(* BSIM7_12492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66475084781 ops=28287781 p=8 *)
Lemma bsim_12492_00 : halts (TM_from_str "1RB1LG_0LC0RA_---1RD_1RE0LB_1LF1RB_1LD0LA_1RD0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28287797). vm_cast_no_check (eq_refl (Some true)). Qed.
