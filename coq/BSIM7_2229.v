(* BSIM7_2229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53409417698449 ops=31368313 p=7 *)
Lemma bsim_2229_00 : halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_1LE0LD_1LF0LC_1RG---_0RD1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31368329). vm_cast_no_check (eq_refl (Some true)). Qed.
