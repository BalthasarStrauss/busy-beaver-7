(* BSIM7_7882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138862888454822 ops=33097293 p=7 *)
Lemma bsim_7882_00 : halts (TM_from_str "1RB1LC_1LA1RF_1RA0LD_1LE0LE_0LC0RE_1RG1LE_---1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33097309). vm_cast_no_check (eq_refl (Some true)). Qed.
