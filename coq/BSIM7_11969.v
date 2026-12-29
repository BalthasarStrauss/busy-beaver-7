(* BSIM7_11969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46726830410 ops=24958442 p=12 *)
Lemma bsim_11969_00 : halts (TM_from_str "1RB1LF_1LC0RF_0LE1LD_1LB0LA_1RA1LF_0LE1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24958458). vm_cast_no_check (eq_refl (Some true)). Qed.
