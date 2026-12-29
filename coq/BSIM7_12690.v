(* BSIM7_12690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145606137563 ops=29158968 p=12 *)
Lemma bsim_12690_00 : halts (TM_from_str "1RB1RD_1RC0LG_0LD0LF_0RE1RE_0RF---_1RG0RA_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158984). vm_cast_no_check (eq_refl (Some true)). Qed.
