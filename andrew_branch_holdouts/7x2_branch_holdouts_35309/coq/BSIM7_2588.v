(* BSIM7_2588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929932920049 ops=17839218 p=12 *)
Lemma bsim_2588_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1LD1LF_0LE1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17839234). vm_cast_no_check (eq_refl (Some true)). Qed.
