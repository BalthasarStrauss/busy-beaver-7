(* BSIM7_7557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59586629334463 ops=24392619 p=12 *)
Lemma bsim_7557_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA1LF_1RB0RE_1RG0LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392635). vm_cast_no_check (eq_refl (Some true)). Qed.
