(* BSIM7_5044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46352085132085 ops=30938361 p=12 *)
Lemma bsim_5044_00 : halts (TM_from_str "1RB0RE_0RC1RF_1LC0LD_1LE1RG_1RB0LD_0RA0RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30938377). vm_cast_no_check (eq_refl (Some true)). Qed.
