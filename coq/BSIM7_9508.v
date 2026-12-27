(* BSIM7_9508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98969793276244 ops=42598115 p=12 *)
Lemma bsim_9508_00 : halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RF_1RD0LF_0RG1RD_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598131). vm_cast_no_check (eq_refl (Some true)). Qed.
