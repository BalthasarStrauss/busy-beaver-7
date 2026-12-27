(* BSIM7_5235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29704245592818 ops=25964965 p=12 *)
Lemma bsim_5235_00 : halts (TM_from_str "1RB0LE_1RC1RG_0LD0LC_1RD1RE_1LF0RA_0RE1LC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25964981). vm_cast_no_check (eq_refl (Some true)). Qed.
