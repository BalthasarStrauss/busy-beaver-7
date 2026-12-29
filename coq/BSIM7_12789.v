(* BSIM7_12789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55450462072 ops=22528693 p=12 *)
Lemma bsim_12789_00 : halts (TM_from_str "1RB1RD_1LC1RA_1LE1LD_0RE0LG_0RF0LC_---1RG_1RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22528709). vm_cast_no_check (eq_refl (Some true)). Qed.
