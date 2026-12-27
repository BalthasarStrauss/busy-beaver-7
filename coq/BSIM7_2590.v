(* BSIM7_2590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45596637999371 ops=27546209 p=6 *)
Lemma bsim_2590_00 : halts (TM_from_str "1RB0LD_1RC0RB_1RD0RE_1LA0LD_1RF1RA_0RB1RG_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27546225). vm_cast_no_check (eq_refl (Some true)). Qed.
