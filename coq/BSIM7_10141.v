(* BSIM7_10141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6966831435763 ops=32154470 p=12 *)
Lemma bsim_10141_00 : halts (TM_from_str "1RB1RG_1RC0LG_0RD1RB_1LE0RA_1LF0LE_1RC1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32154486). vm_cast_no_check (eq_refl (Some true)). Qed.
