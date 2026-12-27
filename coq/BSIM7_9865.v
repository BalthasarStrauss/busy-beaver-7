(* BSIM7_9865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=304367497989570 ops=43185933 p=12 *)
Lemma bsim_9865_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LF1RE_0RF---_1LG1LD_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43185949). vm_cast_no_check (eq_refl (Some true)). Qed.
