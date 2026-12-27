(* BSIM7_9195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=705948134711 ops=37511777 p=9 *)
Lemma bsim_9195_00 : halts (TM_from_str "1RB1LA_1RC0LB_1LD0RE_---1LE_0RG0RF_1RD1RA_0RA0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37511793). vm_cast_no_check (eq_refl (Some true)). Qed.
