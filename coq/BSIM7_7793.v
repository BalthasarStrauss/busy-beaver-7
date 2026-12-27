(* BSIM7_7793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081256674935 ops=30718269 p=12 *)
Lemma bsim_7793_00 : halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1LE0LF_1LC0LE_1RC1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718285). vm_cast_no_check (eq_refl (Some true)). Qed.
