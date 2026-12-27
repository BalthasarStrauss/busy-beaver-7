(* BSIM7_6451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773924807521 ops=30254034 p=12 *)
Lemma bsim_6451_00 : halts (TM_from_str "1RB0LE_0RC0RG_0LD0LF_1LA0RF_0RE1LF_1LC---_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254050). vm_cast_no_check (eq_refl (Some true)). Qed.
