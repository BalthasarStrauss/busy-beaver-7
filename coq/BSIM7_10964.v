(* BSIM7_10964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572211091326 ops=46401230 p=12 *)
Lemma bsim_10964_00 : halts (TM_from_str "1RB1RF_1LC0RF_1RF0RD_0RC1LE_0LD0LE_1RA0LG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401246). vm_cast_no_check (eq_refl (Some true)). Qed.
