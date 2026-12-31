(* BSIM7_18182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979374 ops=21075843 p=12 *)
Lemma bsim_18182_00 : halts (TM_from_str "1RB1RD_1LC1RB_0LE1LD_1LC0LF_1RE0RB_1LG0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
