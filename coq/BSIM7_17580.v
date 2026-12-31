(* BSIM7_17580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44664366944465 ops=24822889 p=12 *)
Lemma bsim_17580_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1LA1LF_1LD0RB_0LG0RA_0LG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24822905). vm_cast_no_check (eq_refl (Some true)). Qed.
