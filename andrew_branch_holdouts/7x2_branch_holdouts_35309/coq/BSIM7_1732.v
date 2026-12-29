(* BSIM7_1732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=772734319011 ops=4539717 p=12 *)
Lemma bsim_1732_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1LG_1LF0LD_0LA1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4539733). vm_cast_no_check (eq_refl (Some true)). Qed.
