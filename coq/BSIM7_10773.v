(* BSIM7_10773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124058479517825 ops=45212145 p=8 *)
Lemma bsim_10773_00 : halts (TM_from_str "1RB1RE_1RC0LC_1LD0RA_0LA0RB_1LF1RG_---1LD_1LD1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45212161). vm_cast_no_check (eq_refl (Some true)). Qed.
