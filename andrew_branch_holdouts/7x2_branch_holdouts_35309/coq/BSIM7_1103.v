(* BSIM7_1103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175868254596 ops=2200640 p=10 *)
Lemma bsim_1103_00 : halts (TM_from_str "1RB1RF_1LC1RD_1RD0LB_0RE0RA_0LF1LE_0RG0LE_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 2200656). vm_cast_no_check (eq_refl (Some true)). Qed.
