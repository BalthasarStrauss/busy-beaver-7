(* BSIM7_10683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21966776066092 ops=41302430 p=10 *)
Lemma bsim_10683_00 : halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA0LE_0RA0LF_1RE1LG_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41302446). vm_cast_no_check (eq_refl (Some true)). Qed.
