(* BSIM7_5783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109692676261019 ops=27042480 p=12 *)
Lemma bsim_5783_00 : halts (TM_from_str "1RB1LC_1RC0RG_1RD0RE_1LA0RF_0RD0LF_0LA1RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27042496). vm_cast_no_check (eq_refl (Some true)). Qed.
