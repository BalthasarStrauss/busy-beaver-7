(* BSIM7_18225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19409653411499 ops=22251544 p=12 *)
Lemma bsim_18225_00 : halts (TM_from_str "1RB---_1LC0RG_1LE0LD_1LE0RG_0LF1LC_1LA0LE_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22251560). vm_cast_no_check (eq_refl (Some true)). Qed.
