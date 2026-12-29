(* BSIM7_14622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79244372787932 ops=25501204 p=12 *)
Lemma bsim_14622_00 : halts (TM_from_str "1RB1LF_1LC1LB_0LE1RD_---0LB_1LF1RA_1LG0RF_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25501220). vm_cast_no_check (eq_refl (Some true)). Qed.
