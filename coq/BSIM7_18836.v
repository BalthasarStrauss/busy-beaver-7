(* BSIM7_18836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48884090976 ops=25112513 p=12 *)
Lemma bsim_18836_00 : halts (TM_from_str "1RB0RF_0RC0LG_1LD0LF_1LE1RE_---0LF_1RA1RD_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.
