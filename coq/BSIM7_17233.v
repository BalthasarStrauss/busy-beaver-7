(* BSIM7_17233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32907373964624 ops=22052422 p=12 *)
Lemma bsim_17233_00 : halts (TM_from_str "1RB0LG_0LC0RE_0LE1LD_0LB---_1LF1RG_1LA1RB_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22052438). vm_cast_no_check (eq_refl (Some true)). Qed.
