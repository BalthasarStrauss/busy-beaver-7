(* BSIM7_9163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156773260225258 ops=32143341 p=8 *)
Lemma bsim_9163_00 : halts (TM_from_str "1RB0RF_1RC0LG_0RD---_1LE0LA_1RA0LD_1RG0RE_0LE1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32143357). vm_cast_no_check (eq_refl (Some true)). Qed.
