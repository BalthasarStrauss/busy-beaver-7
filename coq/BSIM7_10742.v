(* BSIM7_10742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104241968882050 ops=45047458 p=12 *)
Lemma bsim_10742_00 : halts (TM_from_str "1RB0LF_1LC1RG_0LD0LC_1RE1RB_1RF---_1RG1RA_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45047474). vm_cast_no_check (eq_refl (Some true)). Qed.
