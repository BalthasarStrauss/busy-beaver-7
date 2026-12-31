(* BSIM7_16116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443598 ops=20306528 p=12 *)
Lemma bsim_16116_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RD0LD_1LE---_1LF1LE_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
