(* BSIM7_11563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76493561233317 ops=30692543 p=12 *)
Lemma bsim_11563_00 : halts (TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_1RC0LF_1LG---_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30692559). vm_cast_no_check (eq_refl (Some true)). Qed.
