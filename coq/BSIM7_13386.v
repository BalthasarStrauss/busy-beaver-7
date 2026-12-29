(* BSIM7_13386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53011559637340 ops=30732802 p=7 *)
Lemma bsim_13386_00 : halts (TM_from_str "1RB0RC_1LA0LD_1LE1LD_1LB1LC_1RF0LG_0RD0RF_0LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30732818). vm_cast_no_check (eq_refl (Some true)). Qed.
