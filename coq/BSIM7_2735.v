(* BSIM7_2735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89324826085152 ops=28260221 p=12 *)
Lemma bsim_2735_00 : halts (TM_from_str "1RB1RE_0RC0RE_1LB0LD_1LA---_1RF1LF_1LG0RA_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28260237). vm_cast_no_check (eq_refl (Some true)). Qed.
