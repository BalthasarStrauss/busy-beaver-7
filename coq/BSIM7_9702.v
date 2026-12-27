(* BSIM7_9702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220264609081849 ops=37213591 p=12 *)
Lemma bsim_9702_00 : halts (TM_from_str "1RB1RG_1LC0RF_0RD0LD_1LE1LA_1LA---_1RC0RG_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37213607). vm_cast_no_check (eq_refl (Some true)). Qed.
