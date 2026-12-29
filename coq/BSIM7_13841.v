(* BSIM7_13841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806138635891 ops=22521820 p=12 *)
Lemma bsim_13841_00 : halts (TM_from_str "1RB0RA_1LC1LG_1RA1LD_1LE0LE_0LF0RF_1RD0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22521836). vm_cast_no_check (eq_refl (Some true)). Qed.
