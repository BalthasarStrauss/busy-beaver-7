(* BSIM7_15951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38821290881076 ops=20138879 p=12 *)
Lemma bsim_15951_00 : halts (TM_from_str "1RB0RE_1RC0RF_1LD0LA_1LE0LD_1RA0LD_0RD0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20138895). vm_cast_no_check (eq_refl (Some true)). Qed.
