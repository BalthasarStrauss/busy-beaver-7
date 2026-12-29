(* BSIM7_13997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696687817114 ops=23298355 p=12 *)
Lemma bsim_13997_00 : halts (TM_from_str "1RB1RG_1LC0LD_---1LD_1LE1RA_1LF0LE_1RD0RB_0RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298371). vm_cast_no_check (eq_refl (Some true)). Qed.
