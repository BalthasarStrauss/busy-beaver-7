(* BSIM7_12991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907570233515 ops=25096221 p=4 *)
Lemma bsim_12991_00 : halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1RC1LF_1RA0LF_1RE1LE_0LA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25096237). vm_cast_no_check (eq_refl (Some true)). Qed.
