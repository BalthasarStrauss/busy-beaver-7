(* BSIM7_16107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20293402022222 ops=20254255 p=12 *)
Lemma bsim_16107_00 : halts (TM_from_str "1RB0RE_0RC1RE_1RD0RG_1LE1LA_1RA0LF_1LE0LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20254271). vm_cast_no_check (eq_refl (Some true)). Qed.
