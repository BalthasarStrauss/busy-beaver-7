(* BSIM7_7683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34206725042171 ops=27891590 p=10 *)
Lemma bsim_7683_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LA1LD_0LE0LA_1LA1LG_1RB0RF_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27891606). vm_cast_no_check (eq_refl (Some true)). Qed.
