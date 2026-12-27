(* BSIM7_5577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27811251888659 ops=26523596 p=10 *)
Lemma bsim_5577_00 : halts (TM_from_str "1RB0LC_0RC1RF_1RD0RG_1LE0LE_1LF0LD_1RA0RE_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26523612). vm_cast_no_check (eq_refl (Some true)). Qed.
