(* BSIM7_10753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95449258096330 ops=45089877 p=12 *)
Lemma bsim_10753_00 : halts (TM_from_str "1RB1RE_1RC---_1LD0LC_0RE1RE_1RG0RF_1LG1RF_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45089893). vm_cast_no_check (eq_refl (Some true)). Qed.
