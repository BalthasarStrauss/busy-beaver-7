(* BSIM7_15358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188917263 ops=26433871 p=12 *)
Lemma bsim_15358_00 : halts (TM_from_str "1RB1LC_1LB0LC_1LD---_1RE1LG_1LF1RE_0LB1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
