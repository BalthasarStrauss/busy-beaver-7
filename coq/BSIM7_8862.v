(* BSIM7_8862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53939845407370 ops=40834172 p=9 *)
Lemma bsim_8862_00 : halts (TM_from_str "1RB1LE_1RC0LB_1LD0RD_1RE1LB_0RF1LC_1RA1RG_---0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40834188). vm_cast_no_check (eq_refl (Some true)). Qed.
