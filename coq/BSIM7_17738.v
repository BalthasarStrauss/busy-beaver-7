(* BSIM7_17738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61824587662793 ops=24046164 p=12 *)
Lemma bsim_17738_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1RB_1LE0LC_0LF0LA_0LG1LB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24046180). vm_cast_no_check (eq_refl (Some true)). Qed.
