(* BSIM7_9967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44263168659726 ops=43552979 p=6 *)
Lemma bsim_9967_00 : halts (TM_from_str "1RB0LB_1RC0RB_1LD0LE_1LA0LC_1LF0RD_0LC1LG_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43552995). vm_cast_no_check (eq_refl (Some true)). Qed.
