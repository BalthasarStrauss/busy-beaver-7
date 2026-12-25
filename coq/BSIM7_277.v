(* BSIM7_277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10877155630369 ops=38439630 p=12 *)
Lemma bsim_277_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0LG_1LF1LE_0RF1LD_1LA0LC_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38439646). vm_cast_no_check (eq_refl (Some true)). Qed.
