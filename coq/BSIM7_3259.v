(* BSIM7_3259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68372927685 ops=32644166 p=6 *)
Lemma bsim_3259_00 : halts (TM_from_str "1RB1LC_0LC0RD_1LA1LD_0LE1LG_0RA0LF_1LE1LD_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32644182). vm_cast_no_check (eq_refl (Some true)). Qed.
