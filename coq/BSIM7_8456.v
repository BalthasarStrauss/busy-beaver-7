(* BSIM7_8456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855719470890 ops=39931016 p=12 *)
Lemma bsim_8456_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LD_1RF1RG_1LB0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39931032). vm_cast_no_check (eq_refl (Some true)). Qed.
