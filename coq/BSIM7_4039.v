(* BSIM7_4039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36607824345 ops=23227628 p=12 *)
Lemma bsim_4039_00 : halts (TM_from_str "1RB1RC_1LC0RE_1LE1RD_0RC0LA_0LG1RF_---1LG_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
