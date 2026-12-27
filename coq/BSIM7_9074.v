(* BSIM7_9074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63974816654 ops=21816099 p=12 *)
Lemma bsim_9074_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD1LG_0RF0LA_1LF0RG_---1LC_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21816115). vm_cast_no_check (eq_refl (Some true)). Qed.
