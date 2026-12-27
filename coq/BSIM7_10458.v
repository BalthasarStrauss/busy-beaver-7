(* BSIM7_10458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95036905976069 ops=44587501 p=12 *)
Lemma bsim_10458_00 : halts (TM_from_str "1RB---_1LC0RE_1LA1LD_0LC1LB_1RF0RG_0RA0LG_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44587517). vm_cast_no_check (eq_refl (Some true)). Qed.
