(* BSIM7_3662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19261535783714 ops=21877424 p=12 *)
Lemma bsim_3662_00 : halts (TM_from_str "1RB1RE_1RC0LC_1LD0RG_1LE1RA_1LF0LE_1LA0RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21877440). vm_cast_no_check (eq_refl (Some true)). Qed.
