(* BSIM7_7718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44021010314284 ops=28904293 p=10 *)
Lemma bsim_7718_00 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_1RG1RA_1LE1RF_0RG1RD_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28904309). vm_cast_no_check (eq_refl (Some true)). Qed.
