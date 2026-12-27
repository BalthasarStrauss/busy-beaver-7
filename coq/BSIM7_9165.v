(* BSIM7_9165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74680295648 ops=32412975 p=12 *)
Lemma bsim_9165_00 : halts (TM_from_str "1RB1RF_1LC0RC_1LD1LA_0LE0LE_1RA1LE_1RG0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.
