(* BSIM7_6994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98929649754936 ops=29062539 p=12 *)
Lemma bsim_6994_00 : halts (TM_from_str "1RB0LF_1RC0RD_0RD---_1RE1RG_1RF0RF_1LA0LA_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29062555). vm_cast_no_check (eq_refl (Some true)). Qed.
