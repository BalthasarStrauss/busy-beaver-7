(* BSIM7_12450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26054663462763 ops=22792435 p=12 *)
Lemma bsim_12450_00 : halts (TM_from_str "1RB1RG_0RC1RA_1RD0LA_0RE1RB_1RF1LF_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792451). vm_cast_no_check (eq_refl (Some true)). Qed.
