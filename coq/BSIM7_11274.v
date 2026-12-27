(* BSIM7_11274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49180335641158 ops=46809938 p=12 *)
Lemma bsim_11274_00 : halts (TM_from_str "1RB0LE_1RC0RE_1LD0RF_0LA1LA_1RA1LD_0RA1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46809954). vm_cast_no_check (eq_refl (Some true)). Qed.
