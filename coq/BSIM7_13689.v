(* BSIM7_13689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28644525712576 ops=20852056 p=12 *)
Lemma bsim_13689_00 : halts (TM_from_str "1RB1RE_0RC0LC_1LD0RF_0LA0LE_1LF0LD_0LG0RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20852072). vm_cast_no_check (eq_refl (Some true)). Qed.
