(* BSIM7_1695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2202982123138 ops=4099933 p=12 *)
Lemma bsim_1695_00 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4099949). vm_cast_no_check (eq_refl (Some true)). Qed.
