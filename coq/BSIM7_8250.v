(* BSIM7_8250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1911457574931 ops=38612977 p=12 *)
Lemma bsim_8250_00 : halts (TM_from_str "1RB0RE_1LC0LG_0RC0LD_1RE0LB_1RF---_1RA0RB_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38612993). vm_cast_no_check (eq_refl (Some true)). Qed.
