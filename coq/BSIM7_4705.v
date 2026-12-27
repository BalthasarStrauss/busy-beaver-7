(* BSIM7_4705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64174572469226 ops=31231896 p=12 *)
Lemma bsim_4705_00 : halts (TM_from_str "1RB0LG_0RC1LD_1RD1RE_1LB1LB_---1RF_1RF0RA_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31231912). vm_cast_no_check (eq_refl (Some true)). Qed.
