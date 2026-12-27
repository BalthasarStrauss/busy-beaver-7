(* BSIM7_8392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112932054670 ops=39448058 p=12 *)
Lemma bsim_8392_00 : halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_1LA0RF_1LG1RA_---0LE_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39448074). vm_cast_no_check (eq_refl (Some true)). Qed.
