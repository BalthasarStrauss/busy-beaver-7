(* BSIM7_6184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639835495063 ops=34342108 p=7 *)
Lemma bsim_6184_00 : halts (TM_from_str "1RB1LE_0LC1RD_0LE0LD_0RC1LG_1LF---_1RB0LA_1LF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
