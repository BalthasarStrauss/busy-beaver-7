(* BSIM7_1800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85101595603 ops=5845272 p=8 *)
Lemma bsim_1800_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_0LE0LC_0LA1LF_0RD---_1RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 5845288). vm_cast_no_check (eq_refl (Some true)). Qed.
