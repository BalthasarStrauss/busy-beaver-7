(* BSIM7_8297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7689098591164 ops=38993467 p=6 *)
Lemma bsim_8297_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0LE0LF_1RC1LG_1LA1LG_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38993483). vm_cast_no_check (eq_refl (Some true)). Qed.
