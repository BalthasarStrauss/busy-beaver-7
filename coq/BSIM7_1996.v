(* BSIM7_1996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95162687202794 ops=28753958 p=12 *)
Lemma bsim_1996_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LB_1RF0LA_0LG1RE_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753974). vm_cast_no_check (eq_refl (Some true)). Qed.
