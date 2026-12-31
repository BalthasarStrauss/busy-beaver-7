(* BSIM7_17077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112956645732568 ops=22733215 p=12 *)
Lemma bsim_17077_00 : halts (TM_from_str "1RB1RG_1LC1RA_1RF0LD_0LE0LA_0RB1LG_---0RA_0LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22733231). vm_cast_no_check (eq_refl (Some true)). Qed.
