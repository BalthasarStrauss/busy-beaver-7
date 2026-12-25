(* BSIM7_1301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46651713595669 ops=21386073 p=12 *)
Lemma bsim_1301_00 : halts (TM_from_str "1RB0RE_0RC0LE_1LD0RB_0LE0LC_1RF0LC_0RA0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21386089). vm_cast_no_check (eq_refl (Some true)). Qed.
