(* BSIM7_8821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74878373010260 ops=40701524 p=7 *)
Lemma bsim_8821_00 : halts (TM_from_str "1RB---_0RC1LG_0RD0LC_1RE0LG_1LF1RF_1RA0LD_1RA0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701540). vm_cast_no_check (eq_refl (Some true)). Qed.
