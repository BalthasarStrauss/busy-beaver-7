(* BSIM7_12756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509441869624 ops=38260629 p=6 *)
Lemma bsim_12756_00 : halts (TM_from_str "1RB---_1LC0RF_0RC0LD_1LE1LA_1RB0LF_1LG0RE_1RE0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38260645). vm_cast_no_check (eq_refl (Some true)). Qed.
