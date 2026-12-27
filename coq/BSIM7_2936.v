(* BSIM7_2936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114349406424693 ops=22577197 p=12 *)
Lemma bsim_2936_00 : halts (TM_from_str "1RB1RD_0LC1LB_0LE0LD_1RE0RG_1RF0LA_1RG---_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22577213). vm_cast_no_check (eq_refl (Some true)). Qed.
