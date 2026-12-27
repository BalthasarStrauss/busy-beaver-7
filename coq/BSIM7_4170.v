(* BSIM7_4170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4517714360371 ops=21957989 p=12 *)
Lemma bsim_4170_00 : halts (TM_from_str "1RB1RF_1LC1RG_0RD0LC_0RE---_1RA1RD_1LG0LE_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21958005). vm_cast_no_check (eq_refl (Some true)). Qed.
