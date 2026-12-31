(* BSIM7_17674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038808559892 ops=24863312 p=12 *)
Lemma bsim_17674_00 : halts (TM_from_str "1RB1LD_0LC0RA_1RA1LB_1LE---_1LA1LF_0RC1RG_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24863328). vm_cast_no_check (eq_refl (Some true)). Qed.
