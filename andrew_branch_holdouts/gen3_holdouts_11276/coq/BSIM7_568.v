(* BSIM7_568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64850858694477 ops=21060204 p=12 *)
Lemma bsim_568_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_1RF0RE_1LB0RC_1RA0RF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21060220). vm_cast_no_check (eq_refl (Some true)). Qed.
