(* BSIM7_5337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96358333195863 ops=34448138 p=12 *)
Lemma bsim_5337_00 : halts (TM_from_str "1RB1LC_1LC0RB_0LG0LD_1RE0LD_0LF0RA_---1LD_0LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34448154). vm_cast_no_check (eq_refl (Some true)). Qed.
