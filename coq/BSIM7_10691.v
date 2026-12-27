(* BSIM7_10691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198292 ops=43740786 p=12 *)
Lemma bsim_10691_00 : halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_1RE1LG_1RA---_0LC1RA_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
