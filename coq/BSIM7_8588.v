(* BSIM7_8588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63530010386195 ops=29454323 p=12 *)
Lemma bsim_8588_00 : halts (TM_from_str "1RB0RE_0RC1RF_1RD0LA_1LE0LD_1RA0LD_1RG---_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29454339). vm_cast_no_check (eq_refl (Some true)). Qed.
