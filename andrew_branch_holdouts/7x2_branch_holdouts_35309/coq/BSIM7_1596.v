(* BSIM7_1596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=449345473068 ops=3220282 p=12 *)
Lemma bsim_1596_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LA1LD_1RF1RC_1RF0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3220298). vm_cast_no_check (eq_refl (Some true)). Qed.
