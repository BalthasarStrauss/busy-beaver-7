(* BSIM7_4155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3212784757588 ops=21050311 p=12 *)
Lemma bsim_4155_00 : halts (TM_from_str "1RB0LC_0RC0RB_0LD1RG_1LE1LG_1RF0LD_0LA0RA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21050327). vm_cast_no_check (eq_refl (Some true)). Qed.
