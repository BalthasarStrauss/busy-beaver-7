(* BSIM7_3405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737698108204 ops=38973104 p=12 *)
Lemma bsim_3405_00 : halts (TM_from_str "1RB0LD_0RC0RG_1LB1LD_1LE1LA_---0LF_1LA0LA_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38973120). vm_cast_no_check (eq_refl (Some true)). Qed.
