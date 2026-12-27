(* BSIM7_2407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299456477445902 ops=33260442 p=12 *)
Lemma bsim_2407_00 : halts (TM_from_str "1RB1LC_1LA0RE_0RD1LF_---0LE_1RA1RB_1LA0LG_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33260458). vm_cast_no_check (eq_refl (Some true)). Qed.
