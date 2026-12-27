(* BSIM7_8380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=258228938362779 ops=39385943 p=12 *)
Lemma bsim_8380_00 : halts (TM_from_str "1RB1LG_0RC0LC_1LD0RA_1RE1LF_---1RF_1RG0LF_1RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39385959). vm_cast_no_check (eq_refl (Some true)). Qed.
