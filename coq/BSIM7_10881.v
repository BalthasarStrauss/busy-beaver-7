(* BSIM7_10881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168723470081789 ops=45872031 p=7 *)
Lemma bsim_10881_00 : halts (TM_from_str "1RB0RD_1RC0RA_0LD1RG_1LD0LE_1RG1LF_1RA0LF_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 45872047). vm_cast_no_check (eq_refl (Some true)). Qed.
