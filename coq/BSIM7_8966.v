(* BSIM7_8966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75109661612606 ops=41217988 p=10 *)
Lemma bsim_8966_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_1LE0LE_1LF1LE_0LA0RE_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41218004). vm_cast_no_check (eq_refl (Some true)). Qed.
