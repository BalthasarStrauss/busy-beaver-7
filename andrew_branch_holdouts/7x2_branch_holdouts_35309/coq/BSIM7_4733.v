(* BSIM7_4733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95893046132 ops=55979787 p=12 *)
Lemma bsim_4733_00 : halts (TM_from_str "1RB---_1LC1RB_0RB1LD_1LC0RE_1LF1RD_1LG0LB_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979803). vm_cast_no_check (eq_refl (Some true)). Qed.
