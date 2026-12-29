(* BSIM7_6781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12427839945 ops=199709178 p=11 *)
Lemma bsim_6781_00 : halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1RG---_0LB1RE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 199709194). vm_cast_no_check (eq_refl (Some true)). Qed.
