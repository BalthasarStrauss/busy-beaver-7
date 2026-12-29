(* BSIM7_12084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123053654952283 ops=20984664 p=12 *)
Lemma bsim_12084_00 : halts (TM_from_str "1RB0LF_0LC1RD_1LA0RC_1LE1LC_1LB0LD_0LE1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20984680). vm_cast_no_check (eq_refl (Some true)). Qed.
