(* BSIM7_3900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67240837115176 ops=35243891 p=12 *)
Lemma bsim_3900_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LC1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243907). vm_cast_no_check (eq_refl (Some true)). Qed.
