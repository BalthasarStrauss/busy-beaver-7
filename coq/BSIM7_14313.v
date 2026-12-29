(* BSIM7_14313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553174987508 ops=20305745 p=12 *)
Lemma bsim_14313_00 : halts (TM_from_str "1RB0RD_1LC1LD_1LA0LB_0RE1RA_1LF1LG_1LE0LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20305761). vm_cast_no_check (eq_refl (Some true)). Qed.
