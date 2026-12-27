(* BSIM7_2330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55554716216552 ops=32456642 p=12 *)
Lemma bsim_2330_00 : halts (TM_from_str "1RB1LA_1LA0LC_0LF1LD_1RE1LB_0RC0RE_0LA0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32456658). vm_cast_no_check (eq_refl (Some true)). Qed.
