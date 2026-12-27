(* BSIM7_6392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68972259524142 ops=22480351 p=7 *)
Lemma bsim_6392_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD0RA_1LE0RF_1RA0LE_1LD1RG_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22480367). vm_cast_no_check (eq_refl (Some true)). Qed.
