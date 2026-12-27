(* BSIM7_7243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71702438141 ops=23436640 p=12 *)
Lemma bsim_7243_00 : halts (TM_from_str "1RB1RA_0LC0RD_1LG1LD_1LE0LF_1LA0RC_0RA1LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23436656). vm_cast_no_check (eq_refl (Some true)). Qed.
