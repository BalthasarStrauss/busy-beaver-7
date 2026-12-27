(* BSIM7_5492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199891578310440 ops=34997991 p=10 *)
Lemma bsim_5492_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD0LA_1LD1RA_1RC0LE_0RG0RD_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34998007). vm_cast_no_check (eq_refl (Some true)). Qed.
