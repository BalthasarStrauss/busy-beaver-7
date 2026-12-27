(* BSIM7_10179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509441869625 ops=38367034 p=6 *)
Lemma bsim_10179_00 : halts (TM_from_str "1RB0LC_1RC0LG_1LD0RG_0RD0LE_1LB1LF_1RC---_1LA0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38367050). vm_cast_no_check (eq_refl (Some true)). Qed.
