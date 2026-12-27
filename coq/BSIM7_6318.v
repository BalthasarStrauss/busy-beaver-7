(* BSIM7_6318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241470856474 ops=29850210 p=8 *)
Lemma bsim_6318_00 : halts (TM_from_str "1RB---_1LC0RD_0LF1RB_1RE1RA_0LE0RF_1RG0LG_1LF1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29850226). vm_cast_no_check (eq_refl (Some true)). Qed.
