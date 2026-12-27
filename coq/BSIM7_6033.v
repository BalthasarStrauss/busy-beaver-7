(* BSIM7_6033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199033358199852 ops=37162524 p=12 *)
Lemma bsim_6033_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0LG_0LC1LE_1RB1RC_0RE---_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37162540). vm_cast_no_check (eq_refl (Some true)). Qed.
