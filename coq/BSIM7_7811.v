(* BSIM7_7811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=636065562104 ops=31364297 p=4 *)
Lemma bsim_7811_00 : halts (TM_from_str "1RB0LD_1RC0LC_1LA0RE_1LB0LC_1RC1RF_1RG---_0RD0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31364313). vm_cast_no_check (eq_refl (Some true)). Qed.
