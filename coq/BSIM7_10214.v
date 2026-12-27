(* BSIM7_10214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80861635580923 ops=43779555 p=12 *)
Lemma bsim_10214_00 : halts (TM_from_str "1RB1LD_1RC1LD_1RD0RE_1LA0LA_1RG0RF_0RA1LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43779571). vm_cast_no_check (eq_refl (Some true)). Qed.
