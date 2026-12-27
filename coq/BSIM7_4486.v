(* BSIM7_4486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731005810252 ops=33065193 p=12 *)
Lemma bsim_4486_00 : halts (TM_from_str "1RB1LG_1RC1RG_1LD0RA_---1LE_0LF1LE_1LG1RF_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
