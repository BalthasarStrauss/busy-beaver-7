(* BSIM7_3574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96557329655320 ops=34802817 p=12 *)
Lemma bsim_3574_00 : halts (TM_from_str "1RB1LF_1RC0LC_0RD0RB_0LE1RA_0LA1LG_1LD0RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34802833). vm_cast_no_check (eq_refl (Some true)). Qed.
