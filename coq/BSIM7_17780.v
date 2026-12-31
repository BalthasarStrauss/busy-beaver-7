(* BSIM7_17780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32641891716191 ops=24889750 p=12 *)
Lemma bsim_17780_00 : halts (TM_from_str "1RB0RE_0RC0LG_1RD1RG_1RE1LA_1LF0LE_1RG1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24889766). vm_cast_no_check (eq_refl (Some true)). Qed.
