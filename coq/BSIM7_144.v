(* BSIM7_144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5066551510193488 ops=94371982 p=12 *)
Lemma bsim_144_00 : halts (TM_from_str "1RB1LB_1LC1RF_---0LD_0LE1LF_1RA0RG_1LA0RE_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 94371998). vm_cast_no_check (eq_refl (Some true)). Qed.
