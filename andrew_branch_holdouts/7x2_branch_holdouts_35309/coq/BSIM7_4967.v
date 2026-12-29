(* BSIM7_4967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130913384745 ops=70414822 p=12 *)
Lemma bsim_4967_00 : halts (TM_from_str "1RB1RE_1RC1LG_0RD0RB_1LE0RA_1LF---_0RB0LC_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70414838). vm_cast_no_check (eq_refl (Some true)). Qed.
