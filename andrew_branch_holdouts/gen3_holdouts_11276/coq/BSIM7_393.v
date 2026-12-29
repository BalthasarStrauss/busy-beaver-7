(* BSIM7_393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=449345473082 ops=3220282 p=12 *)
Lemma bsim_393_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3220298). vm_cast_no_check (eq_refl (Some true)). Qed.
