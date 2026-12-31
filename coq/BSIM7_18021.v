(* BSIM7_18021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56699914213228 ops=20863076 p=7 *)
Lemma bsim_18021_00 : halts (TM_from_str "1RB1RA_1LC1LF_1RA0LD_1LE1LB_1RF0LG_0LA0RF_---0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20863092). vm_cast_no_check (eq_refl (Some true)). Qed.
