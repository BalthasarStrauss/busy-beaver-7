(* BSIM7_1302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367651060078 ops=2392257 p=12 *)
Lemma bsim_1302_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD1LA_1RE0LG_1LF0LC_1RE0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392273). vm_cast_no_check (eq_refl (Some true)). Qed.
