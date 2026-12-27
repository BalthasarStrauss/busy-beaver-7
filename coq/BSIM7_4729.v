(* BSIM7_4729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73330893808122 ops=34270742 p=10 *)
Lemma bsim_4729_00 : halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_1RE1LG_0LF0RE_0RD1RC_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34270758). vm_cast_no_check (eq_refl (Some true)). Qed.
