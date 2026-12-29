(* BSIM7_1878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1182703170194 ops=6988165 p=12 *)
Lemma bsim_1878_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6988181). vm_cast_no_check (eq_refl (Some true)). Qed.
