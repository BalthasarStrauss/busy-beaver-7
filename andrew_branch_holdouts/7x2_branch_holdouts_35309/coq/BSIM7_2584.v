(* BSIM7_2584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929938381253 ops=17839218 p=12 *)
Lemma bsim_2584_00 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE1LG_1LF1LD_0LA1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17839234). vm_cast_no_check (eq_refl (Some true)). Qed.
