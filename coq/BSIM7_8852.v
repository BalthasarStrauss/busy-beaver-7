(* BSIM7_8852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70633217183 ops=40813058 p=3 *)
Lemma bsim_8852_00 : halts (TM_from_str "1RB0RG_1RC1LE_1RD0RG_1LB0LF_---1LD_1LD0LA_1RA0LG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 40813074). vm_cast_no_check (eq_refl (Some true)). Qed.
