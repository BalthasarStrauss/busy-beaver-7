(* BSIM7_11374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73275234772658 ops=47106776 p=9 *)
Lemma bsim_11374_00 : halts (TM_from_str "1RB0LC_1LC1LB_1RE1LD_1LA0LB_1RF0RC_1RA0RG_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47106792). vm_cast_no_check (eq_refl (Some true)). Qed.
