(* BSIM7_11810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36123697912 ops=26147761 p=12 *)
Lemma bsim_11810_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LE1RD_1LG0RC_0LF1RG_---0LD_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
