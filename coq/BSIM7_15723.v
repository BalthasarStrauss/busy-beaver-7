(* BSIM7_15723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31267304738178 ops=27223306 p=12 *)
Lemma bsim_15723_00 : halts (TM_from_str "1RB0RC_1LC0RG_---0LD_1LE1LB_1LF1LD_1LA0RA_0RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27223322). vm_cast_no_check (eq_refl (Some true)). Qed.
