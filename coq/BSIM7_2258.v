(* BSIM7_2258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116448648453662 ops=31539070 p=12 *)
Lemma bsim_2258_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RF0RG_0RB1RA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31539086). vm_cast_no_check (eq_refl (Some true)). Qed.
