(* BSIM7_16155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28395629328 ops=20592557 p=12 *)
Lemma bsim_16155_00 : halts (TM_from_str "1RB0LG_0LC0RE_1LD0LD_1LA0LE_0RC0RF_1LC1RF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20592573). vm_cast_no_check (eq_refl (Some true)). Qed.
