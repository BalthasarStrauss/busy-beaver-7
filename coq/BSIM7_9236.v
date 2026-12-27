(* BSIM7_9236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821408594031 ops=41514163 p=8 *)
Lemma bsim_9236_00 : halts (TM_from_str "1RB0LE_0RC1LA_1RD0LE_1LB1RF_1RB1LE_1RG0RD_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514179). vm_cast_no_check (eq_refl (Some true)). Qed.
