(* BSIM7_5668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109890 ops=88783930 p=9 *)
Lemma bsim_5668_00 : halts (TM_from_str "1RB0LD_1LC0RG_---1LD_0RE1LD_0LA1LF_1LA1RF_0RC0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
