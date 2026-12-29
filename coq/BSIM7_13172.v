(* BSIM7_13172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56655073017 ops=27866616 p=8 *)
Lemma bsim_13172_00 : halts (TM_from_str "1RB0LE_1RC0RG_0RD1LA_1LE0LE_1RC1LF_1LA1LE_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27866632). vm_cast_no_check (eq_refl (Some true)). Qed.
