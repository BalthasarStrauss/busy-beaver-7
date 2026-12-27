(* BSIM7_9379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100534943394 ops=42133336 p=6 *)
Lemma bsim_9379_00 : halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_1LE0RE_1RF1LC_---1RG_0RC0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42133352). vm_cast_no_check (eq_refl (Some true)). Qed.
