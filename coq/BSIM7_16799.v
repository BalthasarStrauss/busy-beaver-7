(* BSIM7_16799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17467464914254 ops=22263541 p=12 *)
Lemma bsim_16799_00 : halts (TM_from_str "1RB1RE_1RC0RB_1LD0RA_0LE0LD_0RF1LG_1LB---_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22263557). vm_cast_no_check (eq_refl (Some true)). Qed.
