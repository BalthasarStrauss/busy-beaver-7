(* BSIM7_10011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571985733971 ops=43740786 p=12 *)
Lemma bsim_10011_00 : halts (TM_from_str "1RB1RF_0LC0RF_1LD0RC_0LE0LD_1RF1LD_1RA0LG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
