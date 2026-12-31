(* BSIM7_16860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48754372056 ops=23215704 p=12 *)
Lemma bsim_16860_00 : halts (TM_from_str "1RB1LD_0RC0LE_1RD1RB_1LA0RB_1LF1RE_---0LG_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23215720). vm_cast_no_check (eq_refl (Some true)). Qed.
