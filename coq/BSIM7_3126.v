(* BSIM7_3126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57818729360095 ops=37598079 p=12 *)
Lemma bsim_3126_00 : halts (TM_from_str "1RB0LB_1LC0LD_1RE1LA_1LC1LD_---0RF_0LA1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37598095). vm_cast_no_check (eq_refl (Some true)). Qed.
