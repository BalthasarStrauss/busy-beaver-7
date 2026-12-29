(* BSIM7_2789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13837370156517 ops=23905131 p=12 *)
Lemma bsim_2789_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_0RG0RE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23905147). vm_cast_no_check (eq_refl (Some true)). Qed.
