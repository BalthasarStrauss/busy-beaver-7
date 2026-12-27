(* BSIM7_6881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95224586827 ops=30740580 p=12 *)
Lemma bsim_6881_00 : halts (TM_from_str "1RB1LC_1LC0RA_0LD1LD_1LE1RG_1RF1LD_---1RE_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30740596). vm_cast_no_check (eq_refl (Some true)). Qed.
