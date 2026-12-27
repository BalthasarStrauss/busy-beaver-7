(* BSIM7_5766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32700256630648 ops=25510730 p=12 *)
Lemma bsim_5766_00 : halts (TM_from_str "1RB0RE_1RC0RG_1LD0RB_1LF0LE_1RF0LD_1RA0LE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25510746). vm_cast_no_check (eq_refl (Some true)). Qed.
