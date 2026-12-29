(* BSIM7_12888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84599846806181 ops=35611493 p=12 *)
Lemma bsim_12888_00 : halts (TM_from_str "1RB1LA_0RC0LG_1RD0RE_1RE0LD_1LF0RB_---1LD_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35611509). vm_cast_no_check (eq_refl (Some true)). Qed.
