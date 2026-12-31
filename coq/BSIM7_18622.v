(* BSIM7_18622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26288113680 ops=23996331 p=12 *)
Lemma bsim_18622_00 : halts (TM_from_str "1RB0LE_1RC---_1RD0LF_1LA1RC_0RG1LC_1LC1RE_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996347). vm_cast_no_check (eq_refl (Some true)). Qed.
