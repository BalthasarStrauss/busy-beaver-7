(* BSIM7_2280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082582766621 ops=31914769 p=12 *)
Lemma bsim_2280_00 : halts (TM_from_str "1RB1LD_1RC1LE_1LA---_1LA0LD_0RF1RE_1RG1RB_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31914785). vm_cast_no_check (eq_refl (Some true)). Qed.
