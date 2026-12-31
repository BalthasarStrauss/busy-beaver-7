(* BSIM7_15813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152231364324420 ops=27271595 p=12 *)
Lemma bsim_15813_00 : halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1LE0LB_0LB0RC_1RF1RG_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27271611). vm_cast_no_check (eq_refl (Some true)). Qed.
