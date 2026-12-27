(* BSIM7_3459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196244277762392 ops=39479891 p=8 *)
Lemma bsim_3459_00 : halts (TM_from_str "1RB1LE_1LC0RF_0RA0RD_1RG0LB_1LA1RC_1RA0RE_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39479907). vm_cast_no_check (eq_refl (Some true)). Qed.
