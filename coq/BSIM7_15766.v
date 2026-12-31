(* BSIM7_15766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43586045821434 ops=20732981 p=12 *)
Lemma bsim_15766_00 : halts (TM_from_str "1RB1LA_1RC0LD_1LA1RG_0LE0RD_1LF---_0LA0LB_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20732997). vm_cast_no_check (eq_refl (Some true)). Qed.
