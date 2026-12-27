(* BSIM7_4557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91735438718 ops=25292851 p=12 *)
Lemma bsim_4557_00 : halts (TM_from_str "1RB0RC_1LC0RF_0RF1LD_0LE1LB_1LB1LG_0RB1RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25292867). vm_cast_no_check (eq_refl (Some true)). Qed.
