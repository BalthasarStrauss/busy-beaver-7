(* BSIM7_16232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=442893974847 ops=20990082 p=7 *)
Lemma bsim_16232_00 : halts (TM_from_str "1RB0RE_0RC0RD_1LA0RG_1LE1RA_0LF0LE_0RA1LD_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20990098). vm_cast_no_check (eq_refl (Some true)). Qed.
