(* BSIM7_16425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50315162766817 ops=21805225 p=10 *)
Lemma bsim_16425_00 : halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1LC1LD_---1RF_0RA0RC_0LB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21805241). vm_cast_no_check (eq_refl (Some true)). Qed.
