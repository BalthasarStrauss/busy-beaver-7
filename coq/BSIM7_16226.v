(* BSIM7_16226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43357378987275 ops=20977017 p=12 *)
Lemma bsim_16226_00 : halts (TM_from_str "1RB0LC_1RC0RC_1RD0RG_1LE0LD_1LF1LD_0LA---_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20977033). vm_cast_no_check (eq_refl (Some true)). Qed.
