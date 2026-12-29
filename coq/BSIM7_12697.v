(* BSIM7_12697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773852822182 ops=30254022 p=12 *)
Lemma bsim_12697_00 : halts (TM_from_str "1RB0LD_0RC0RB_0LD1LA_0RE1LE_1LF---_0LG0LE_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254038). vm_cast_no_check (eq_refl (Some true)). Qed.
