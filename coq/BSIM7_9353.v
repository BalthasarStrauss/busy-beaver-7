(* BSIM7_9353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144479511692440 ops=41996843 p=9 *)
Lemma bsim_9353_00 : halts (TM_from_str "1RB1RE_0RC0LG_1LD1RF_0LA---_1RC0LB_1LG0RD_1LE1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41996859). vm_cast_no_check (eq_refl (Some true)). Qed.
