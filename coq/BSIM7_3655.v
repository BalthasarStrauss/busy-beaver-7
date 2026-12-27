(* BSIM7_3655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16012019483260 ops=21307499 p=7 *)
Lemma bsim_3655_00 : halts (TM_from_str "1RB1RE_1LC1LB_1RA0LD_0RA1LB_1RG0RF_0RD1RA_---1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21307515). vm_cast_no_check (eq_refl (Some true)). Qed.
