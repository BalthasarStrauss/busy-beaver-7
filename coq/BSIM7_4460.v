(* BSIM7_4460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58903030788368 ops=29106034 p=12 *)
Lemma bsim_4460_00 : halts (TM_from_str "1RB1RE_1RC0LG_1LD0RA_0LF0LE_0RC0LE_1LE1LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29106050). vm_cast_no_check (eq_refl (Some true)). Qed.
