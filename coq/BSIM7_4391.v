(* BSIM7_4391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19574259898819 ops=20839671 p=12 *)
Lemma bsim_4391_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LA0RF_1LE0LD_1LA0LE_0RC1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20839687). vm_cast_no_check (eq_refl (Some true)). Qed.
