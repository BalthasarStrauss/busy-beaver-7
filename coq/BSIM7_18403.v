(* BSIM7_18403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21543930213345 ops=23199654 p=8 *)
Lemma bsim_18403_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0RD0LE_1LA1LD_1LE1LG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23199670). vm_cast_no_check (eq_refl (Some true)). Qed.
