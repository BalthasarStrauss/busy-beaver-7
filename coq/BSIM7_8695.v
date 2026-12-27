(* BSIM7_8695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=303426504694 ops=40370742 p=4 *)
Lemma bsim_8695_00 : halts (TM_from_str "1RB0RG_0RC0RE_1RD1RE_1LE0LB_1RF0LD_1RB0RA_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 40370758). vm_cast_no_check (eq_refl (Some true)). Qed.
