(* BSIM7_12488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333984250525 ops=27303474 p=9 *)
Lemma bsim_12488_00 : halts (TM_from_str "1RB0RD_1RC0LD_0LA0LD_1RE0LE_1RF0LE_1LB0RG_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27303490). vm_cast_no_check (eq_refl (Some true)). Qed.
