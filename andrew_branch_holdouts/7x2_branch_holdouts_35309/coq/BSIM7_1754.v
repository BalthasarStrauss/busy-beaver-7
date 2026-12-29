(* BSIM7_1754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208351247710 ops=4649256 p=6 *)
Lemma bsim_1754_00 : halts (TM_from_str "1RB---_0LC0RC_1LG0LD_1LE0LA_1LF0RG_1LB0LE_1RE0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 4649272). vm_cast_no_check (eq_refl (Some true)). Qed.
