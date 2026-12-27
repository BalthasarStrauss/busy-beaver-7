(* BSIM7_5543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11674946554312 ops=22578167 p=12 *)
Lemma bsim_5543_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1RF0RC_1RA0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22578183). vm_cast_no_check (eq_refl (Some true)). Qed.
