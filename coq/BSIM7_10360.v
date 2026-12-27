(* BSIM7_10360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133452933119956 ops=44137540 p=10 *)
Lemma bsim_10360_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LA1RB_0RE0RG_1RC1LA_1LA0LF_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44137556). vm_cast_no_check (eq_refl (Some true)). Qed.
