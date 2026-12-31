(* BSIM7_16751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39002144252901 ops=22886025 p=12 *)
Lemma bsim_16751_00 : halts (TM_from_str "1RB1LE_0RC1RG_1LD0RA_1LE---_0LA0LF_0LD0LF_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22886041). vm_cast_no_check (eq_refl (Some true)). Qed.
