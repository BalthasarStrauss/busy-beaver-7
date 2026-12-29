(* BSIM7_1537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=229063874098 ops=2882464 p=12 *)
Lemma bsim_1537_00 : halts (TM_from_str "1RB0LF_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2882480). vm_cast_no_check (eq_refl (Some true)). Qed.
