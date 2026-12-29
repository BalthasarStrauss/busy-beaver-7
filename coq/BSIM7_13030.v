(* BSIM7_13030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7584833360762 ops=29177616 p=11 *)
Lemma bsim_13030_00 : halts (TM_from_str "1RB0LA_0LC0RD_---1RD_1RE1LG_0RF0RA_1RG0RB_1LD0LG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 29177632). vm_cast_no_check (eq_refl (Some true)). Qed.
