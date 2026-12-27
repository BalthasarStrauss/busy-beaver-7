(* BSIM7_3711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28072865751109 ops=26737028 p=12 *)
Lemma bsim_3711_00 : halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE0LD_1RG1LF_0LA0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26737044). vm_cast_no_check (eq_refl (Some true)). Qed.
