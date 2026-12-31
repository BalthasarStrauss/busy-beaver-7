(* BSIM7_18654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17876611436689 ops=24202439 p=12 *)
Lemma bsim_18654_00 : halts (TM_from_str "1RB1LF_1RC0RE_0RD0RG_1LA0LD_1LC1RE_0LA1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24202455). vm_cast_no_check (eq_refl (Some true)). Qed.
