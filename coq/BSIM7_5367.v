(* BSIM7_5367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17593381436884 ops=22268975 p=9 *)
Lemma bsim_5367_00 : halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE0LE_1RA0LC_0RD1RG_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22268991). vm_cast_no_check (eq_refl (Some true)). Qed.
