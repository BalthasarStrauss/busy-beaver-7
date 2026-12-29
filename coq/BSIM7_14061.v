(* BSIM7_14061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113216628617340 ops=22269410 p=10 *)
Lemma bsim_14061_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD0RD_1RA1LB_0RG1RF_1LB1LA_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22269426). vm_cast_no_check (eq_refl (Some true)). Qed.
