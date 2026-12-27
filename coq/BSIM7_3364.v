(* BSIM7_3364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81343446707285 ops=38576727 p=10 *)
Lemma bsim_3364_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA1LC_1LD1RE_0RA1RF_1RG1RB_---1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38576743). vm_cast_no_check (eq_refl (Some true)). Qed.
