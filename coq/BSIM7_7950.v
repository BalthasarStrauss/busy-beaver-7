(* BSIM7_7950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103079220754 ops=34611581 p=11 *)
Lemma bsim_7950_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RC_1LF0LE_0RG1LD_1LA0RE_1LE1RG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34611597). vm_cast_no_check (eq_refl (Some true)). Qed.
