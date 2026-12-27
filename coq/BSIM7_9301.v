(* BSIM7_9301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139977941609266 ops=41725217 p=12 *)
Lemma bsim_9301_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1RB_0LE0LD_1RB1LF_1LD1LG_1LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41725233). vm_cast_no_check (eq_refl (Some true)). Qed.
