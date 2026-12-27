(* BSIM7_9550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172652180477 ops=42655988 p=12 *)
Lemma bsim_9550_00 : halts (TM_from_str "1RB---_0RC0RE_0LD1RA_1RE1LD_0RF1LF_1RG0LC_0LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42656004). vm_cast_no_check (eq_refl (Some true)). Qed.
