(* BSIM7_12928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106475817520 ops=41384134 p=8 *)
Lemma bsim_12928_00 : halts (TM_from_str "1RB1RA_1RC0RF_0LD0RD_0LE1LC_1LB1LD_1LD1RG_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384150). vm_cast_no_check (eq_refl (Some true)). Qed.
