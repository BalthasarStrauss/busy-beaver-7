(* BSIM7_6456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145610641360 ops=30695605 p=12 *)
Lemma bsim_6456_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1LE0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30695621). vm_cast_no_check (eq_refl (Some true)). Qed.
