(* BSIM7_1693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301625918607 ops=25172760 p=12 *)
Lemma bsim_1693_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LE0RD_1LB0LD_1RF0LD_0LF1LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
