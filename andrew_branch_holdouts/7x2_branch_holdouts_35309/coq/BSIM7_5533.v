(* BSIM7_5533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019798421 ops=88783828 p=9 *)
Lemma bsim_5533_00 : halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA1LD_1RC1LD_1LE0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783844). vm_cast_no_check (eq_refl (Some true)). Qed.
