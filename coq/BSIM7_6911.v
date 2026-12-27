(* BSIM7_6911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179409536290182 ops=35056961 p=12 *)
Lemma bsim_6911_00 : halts (TM_from_str "1RB0RG_1RC0LD_1RD1RB_0RE0RC_0LF1RF_0LA0RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35056977). vm_cast_no_check (eq_refl (Some true)). Qed.
