(* BSIM7_1771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184877981319 ops=26023727 p=10 *)
Lemma bsim_1771_00 : halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB1RB_1LE0RF_---1RA_1RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26023743). vm_cast_no_check (eq_refl (Some true)). Qed.
