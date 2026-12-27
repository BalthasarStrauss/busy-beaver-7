(* BSIM7_5016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86271114731346 ops=27198448 p=10 *)
Lemma bsim_5016_00 : halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LC1RB_1RF1LA_1RC0RG_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27198464). vm_cast_no_check (eq_refl (Some true)). Qed.
