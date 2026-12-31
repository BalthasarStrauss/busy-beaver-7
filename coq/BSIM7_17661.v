(* BSIM7_17661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39414299556717 ops=24134338 p=12 *)
Lemma bsim_17661_00 : halts (TM_from_str "1RB0RD_1RC0LF_1LA0LC_---0LE_1RF1LA_1LC1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134354). vm_cast_no_check (eq_refl (Some true)). Qed.
