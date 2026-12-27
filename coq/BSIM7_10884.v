(* BSIM7_10884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73513084027102 ops=45882348 p=12 *)
Lemma bsim_10884_00 : halts (TM_from_str "1RB1LD_1RC0LC_0LA0RA_0LF0LE_1LF1LG_1LB0LD_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45882364). vm_cast_no_check (eq_refl (Some true)). Qed.
