(* BSIM7_5859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40539609124806 ops=36442033 p=12 *)
Lemma bsim_5859_00 : halts (TM_from_str "1RB0RC_0RC---_0LD0RF_1LE1RE_0LA0LF_1RG1LD_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36442049). vm_cast_no_check (eq_refl (Some true)). Qed.
