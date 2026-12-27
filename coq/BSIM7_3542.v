(* BSIM7_3542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773849692358 ops=30254022 p=12 *)
Lemma bsim_3542_00 : halts (TM_from_str "1RB0LG_1RC0RB_0LD0RB_1LA0RE_1LF---_0LD0LE_0RG1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254038). vm_cast_no_check (eq_refl (Some true)). Qed.
