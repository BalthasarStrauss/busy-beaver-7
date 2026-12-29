(* BSIM7_13493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512595823 ops=22478865 p=12 *)
Lemma bsim_13493_00 : halts (TM_from_str "1RB1LD_1LC1RD_0LE1RB_0RB1RF_1LA0LF_1LG0RB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478881). vm_cast_no_check (eq_refl (Some true)). Qed.
