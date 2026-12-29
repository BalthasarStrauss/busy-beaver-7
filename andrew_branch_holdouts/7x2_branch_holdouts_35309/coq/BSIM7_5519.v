(* BSIM7_5519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084122 ops=88783828 p=9 *)
Lemma bsim_5519_00 : halts (TM_from_str "1RB0LD_0RC0RF_1LD1LE_1RC1LD_---1LA_0LE0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783844). vm_cast_no_check (eq_refl (Some true)). Qed.
