(* BSIM7_4614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081237101784 ops=33164895 p=12 *)
Lemma bsim_4614_00 : halts (TM_from_str "1RB1RD_1RC0LD_1LD0LA_1RF0LE_1LD0LE_0RB0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33164911). vm_cast_no_check (eq_refl (Some true)). Qed.
